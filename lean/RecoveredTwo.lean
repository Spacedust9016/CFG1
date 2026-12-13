import Three

/-! The source may have arbitrarily many variables. The target
uses two symbols closed under all its pushes. Recovery on the source
allows generation by the target pair whenever the starts agree. -/
namespace Branch.Two
open Adic
variable {N A : Type}

def Within (g : Bool → N) (s : List N) := ∀ j ∈ s, ∃ b, g b = j
def Internal (g : Bool → N) (p : Poly N) := ∀ s ∈ p, Within g s
def ClosedPair (G : Grammar N A) (g : Bool → N) := ∀ b a, Internal g (G (g b) a)
def Accessible (G : Grammar N A) (s : List N) (g : Bool → N) :=
  ∀ j, (∃ b, g b = j) ∨ ∃ e, sem G (play G s e) = lit G [j]

theorem Within.append {g : Bool → N} {s t : List N} (a : Within g s) (b : Within g t) :
    Within g (s++t) := fun j hj => (List.mem_append.mp hj).elim (a j) (b j)

theorem play_inside (G : Grammar N A) (g : Bool → N) (cl : ClosedPair G g)
    (t : List N) (ok : Within g t) (e : Expr A) : Internal g (play G t e) := by
  induction e with
  | start => simpa [Internal,play] using ok
  | eps => simp [Internal,Within,play]
  | plus f h hf hh =>
    intro u hu; exact (List.mem_append.mp hu).elim (hf u) (hh u)
  | seq f h hf hh =>
    intro u hu
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    exact (hf v hv).append (hh w hw)
  | take a f ih =>
    intro u hu
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hu
    cases v with
    | nil => contradiction
    | cons i v =>
      obtain ⟨b,hb⟩ := ih _ hv i (by simp)
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      rw [← hb] at hw
      exact (cl b a w hw).append (fun j h => ih _ hv j (List.mem_cons_of_mem _ h))

theorem represented (g : Bool → N) (p : Poly N) (h : Internal g p) :
    ∃ q, subst (letters g) q = p := by
  classical
  let index := fun j => if j = g false then false else true
  have letter (j : N) (e : ∃ b, g b = j) : g (index j) = j := by
    obtain ⟨b,rfl⟩ := e
    unfold index;split
    · exact (by assumption : g b = g false).symm
    · rename_i ne;cases b <;> simp_all
  refine ⟨p.map (List.map index),?_⟩
  rw [rename_poly,List.map_map]
  have fix {X : Type} (l : List X) (f : X → X) (hf : ∀ z ∈ l, f z = z) : l.map f = l := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons,hf z (by simp),ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
  apply fix
  intro s hs
  simp only [Function.comp_apply,List.map_map]
  exact fix _ _ (fun i hi => letter i (h s hs i hi))

theorem by_recovery (G : Grammar N A) (g : Bool → N) (cl : ClosedPair G g)
    (s t : List N) (src : Accessible G s g) (tgt : Within g t)
    (eq : lit G s = lit G t) : Generated G := by
  classical
  have gen (j : N) : ∃ q, sem G (subst (letters g) q) = lit G [j] := by
    rcases src j with ⟨b,rfl⟩|⟨e,h⟩
    · exact ⟨[[b]],by rw [sub_single,stack_one,letters,sem_single]⟩
    obtain ⟨q,hq⟩ := represented g _ (play_inside G g cl t tgt e)
    exact ⟨q,by rw [hq,← replay G s G t eq,h]⟩
  exact ⟨letters g,fun _ => rfl,fun j => Classical.choose (gen j),
    fun j => Classical.choose_spec (gen j)⟩

variable [DecidableEq A] [DecidableEq N]

theorem recovery_compression (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns)
    (g : Bool → N) (cl : ClosedPair G g)
    (s t : List N) (src : Accessible G s g) (tgt : Within g t) :
    Compressible (equations G abc ns) [embed s,embed t] :=
  conditional_generators G abc nd full ns all s t (by_recovery G g cl s t src tgt)

def decideRecovery (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns)
    (g : Bool → N) (cl : ClosedPair G g)
    (s t : List N) (src : Accessible G s g) (tgt : Within g t)
    (us : Unique G s) (ut : Unique G t) : Decidable (∀ w, Language G s w ↔ Language G t w) :=
  decideGuard G abc nd full ns all s t us ut
    (recovery_compression G abc nd full ns all g cl s t src tgt)

end Branch.Two
#print axioms Branch.Two.recovery_compression
