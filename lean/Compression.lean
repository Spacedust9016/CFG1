import Factors
/-! From a finite family of factors to an actual checked certificate.
The bound counts rows. It places no bound on their individual sizes. -/
namespace Branch.Factor
open Adic
variable {N I A : Type} {G : Grammar N A} {R : I → Poly N} {rs : List (Poly N)}

theorem pieces_mod (z : List (Pair N)) (h : ∀ b ∈ z, Modulo rs b.1 b.2) :
    Modulo rs (z.flatMap Prod.fst) (z.flatMap Prod.snd) := by
  induction z with
  | nil => exact .refl _ _
  | cons b z ih =>
    exact (h b (by simp)).plus (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem derivative (pos : Proper R) (sp : Splits G R) (cov : Covers G R rs)
    (p q : Poly N) (hp : Chunk R p) (hq : Chunk R q) (e : sem G p = sem G q) (a : A) :
    Modulo rs (deriv G a p) (deriv G a q) := by
  by_cases np : p = [[]]
  · subst p
    by_cases nq : q = [[]]
    · subst q;exact .refl _ _
    · have bad := congrFun e []
      rw [hq.eps G pos nq] at bad;contradiction
  by_cases nq : q = [[]]
  · subst q
    have bad := congrFun e []
    rw [hp.eps G pos np] at bad;contradiction
  obtain ⟨z,h⟩ := lifted pos sp hp hq np nq a
  have split : Modulo rs (z.flatMap Prod.fst) (z.flatMap Prod.snd) := by
    apply pieces_mod
    intro b hb
    obtain ⟨l,r,k⟩ := h.good b hb
    have ex := k [[]] [[]] (by rwa [unitR,unitR])
    rw [unitR,unitR] at ex
    exact complete pos sp cov _ _ l r ex
  refine (Modulo.formal ?_).trans (split.trans (Modulo.formal ?_))
  · intro f;rw [sum_bind];exact h.lhs f
  · intro f;rw [sum_bind];exact (h.rhs f).symm

def Stable (G : Grammar N A) (rs : List (Poly N)) (p : Poly N) :=
  nullable p = false ∧ ∀ a, Modulo rs (deriv G a p) []

theorem Identity.stable (pos : Proper R) (sp : Splits G R) (cov : Covers G R rs)
    {r : Poly N} (h : Identity G R r) : Stable G rs r := by
  obtain ⟨p,q,hp,hq,e,rfl⟩ := h
  constructor
  · change sem G (p++q) [] = false
    rw [sem_add,e,sx,Bool.xor_self]
  · intro a
    rw [deriv,List.flatMap_append]
    exact (derivative pos sp cov p q hp hq e a).zeroDiff

variable [DecidableEq N]

/-- A useful interface even for comparisons outside the factor family. -/
theorem certify (G : Grammar N A) (abc : List A) (s t : List N) (rs : List (Poly N))
    (h : ∀ p ∈ ([s,t] :: rs), Stable G rs p) :
    ∃ c : Certificate N A, check G abc s t c = true ∧ c.rows = [s,t] :: rs := by
  classical
  let ps := [s,t] :: rs
  have sub (i : Nat) (a : A) : ∃ l, matchPoly (deriv G a (ps[i]?.getD [])) (combine ps l) = true := by
    cases e : ps[i]? with
    | none => exact ⟨[],rfl⟩
    | some p =>
      obtain ⟨uses,hu⟩ := (h p (List.mem_of_getElem? e)).2 a
      refine ⟨uses.map bump,?_⟩
      rw [show ps = [s,t]::rs from rfl,bump_combine]
      exact same_match _ _ (fun f => by simpa [sum] using hu f)
  refine ⟨⟨ps,fun i a => Classical.choose (sub i a)⟩,?_,rfl⟩
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true']
  exact ⟨⟨rfl,fun p hp => (h p hp).1⟩,fun i _ a _ => Classical.choose_spec (sub i a)⟩

theorem bounded (pos : Proper R) (sp : Splits G R)
    (is : List I) (all : ∀ i, i ∈ is) (abc : List A)
    (s t : List N) (hs : Chunk R [s]) (ht : Chunk R [t]) (eq : lit G s = lit G t) :
    ∃ c : Certificate N A, check G abc s t c = true ∧
      c.rows.length = is.length + is.length * is.length + 1 := by
  obtain ⟨rs,cov,ids,len⟩ := finite_rows G R is all
  have root : Identity G R [s,t] :=
    ⟨[s],[t],hs,ht,by rw [sem_single,sem_single,eq],rfl⟩
  obtain ⟨c,ok,hr⟩ := certify G abc s t rs (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact root.stable pos sp cov
    · exact (ids p h).stable pos sp cov)
  exact ⟨c,ok,by rw [hr,List.length_cons,len]⟩

variable [DecidableEq A]

theorem bounded_guard (pos : Proper R) (sp : Splits G R)
    (is : List I) (all : ∀ i, i ∈ is) (abc : List A) (letters : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Chunk R [s]) (ht : Chunk R [t]) (eq : lit G s = lit G t) :
    ∃ ps : List (Poly (N ⊕ A)), ps.head? = some [embed s,embed t] ∧
      Guarded (equations G abc ns) ps ∧
      ps.length = is.length + is.length * is.length + 1 := by
  obtain ⟨c,ok,len⟩ := bounded pos sp is all abc s t hs ht eq
  obtain ⟨head,h⟩ := lift_guarded G abc letters ns full s t c ok
  exact ⟨_,head,h,by simp [liftRows,len]⟩

/-- Pure parity statement. Even the queried stacks need no unambiguity. -/
theorem compress (pos : Proper R) (sp : Splits G R)
    (is : List I) (all : ∀ i, i ∈ is)
    (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Chunk R [s]) (ht : Chunk R [t]) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  intro h
  have vanish := (kernel_closure _ _ (literal G) abc nd letters _ (cover ns abc full letters)
    [embed s,embed t]).mpr h
  have eq : lit G s = lit G t := by
    funext w
    have z := vanish w
    simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z
    rw [lit,lit,run_parity,run_parity]
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z
  obtain ⟨ps,head,guarded,_⟩ := bounded_guard pos sp is all abc letters ns full s t hs ht eq
  exact ⟨ps,head,guarded⟩

def decideFactors (pos : Proper R) (sp : Splits G R)
    (is : List I) (all : ∀ i, i ∈ is)
    (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Chunk R [s]) (ht : Chunk R [t]) (us : Unique G s) (ut : Unique G t) :
    Decidable (∀ w, Language G s w ↔ Language G t w) :=
  decideGuard G abc nd letters ns full s t us ut
    (compress pos sp is all abc nd letters ns full s t hs ht)

end Branch.Factor
#print axioms Branch.Factor.bounded_guard
#print axioms Branch.Factor.compress
#print axioms Branch.Factor.decideFactors
