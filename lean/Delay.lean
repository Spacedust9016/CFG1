import ReplayGuard

/-! A normal form for arbitrary finite guarded proofs. One correction
by right multiples is chosen per row, *before* the input letter is
known. The corrected rows have ordinary polynomial derivative proofs. -/
namespace Branch.Adic.Delay
variable {N A : Type} {G : Grammar N A} {W : List (Poly N)} {p q : Poly N}

/-- Finite sum of right multiples of claims by nonempty stacks. -/
inductive Tail (W : List (Poly N)) : Poly N → Prop
  | zero : Tail W []
  | term (p : Poly N) (hp : p ∈ W) (r : List N) (ne : r ≠ []) : Tail W (inside [] p r)
  | add {p q} : Tail W p → Tail W q → Tail W (p++q)

def Next (G : Grammar N A) (W : List (Poly N)) (p : Poly N) :=
  nullable p = false ∧ ∀ a, Modulo W (deriv G a p) []

def Corrected (G : Grammar N A) (W : List (Poly N)) (p : Poly N) :=
  ∃ c, Tail W c ∧ Next G W (p++c)

def Invariant (G : Grammar N A) (W : List (Poly N)) :=
  ∀ p ∈ W, Corrected G W p

theorem Next.change (h : Next G W p) (e : ∀ f, sum q f = sum p f) : Next G W q := by
  refine ⟨(e _).trans h.1,fun a => Modulo.trans (.formal ?_) (h.2 a)⟩
  intro f;rw [deriv,deriv,sum_bind,sum_bind,e]

theorem Next.add (h : Next G W p) (k : Next G W q) : Next G W (p++q) := by
  constructor
  · rw [nullable,sum_append,← nullable,← nullable,h.1,k.1];rfl
  intro a;rw [deriv,List.flatMap_append]
  exact (h.2 a).plus (k.2 a)

theorem null_next (G : Grammar N A) (W : List (Poly N)) : Next G W [] :=
  ⟨rfl,fun _ => .refl _ _⟩

theorem Next.corrected (h : Next G W p) : Corrected G W p :=
  ⟨[],.zero,by simpa using h⟩

theorem Corrected.change (h : Corrected G W p) (e : ∀ f, sum q f = sum p f) :
    Corrected G W q := by
  obtain ⟨c,t,k⟩ := h
  exact ⟨c,t,k.change (by intro f;rw [sum_append,sum_append,e])⟩

theorem Corrected.add (h : Corrected G W p) (k : Corrected G W q) :
    Corrected G W (p++q) := by
  obtain ⟨c,t,h⟩ := h
  obtain ⟨d,u,k⟩ := k
  refine ⟨c++d,.add t u,(h.add k).change ?_⟩
  intro f;simp [sum_append,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem Tail.corrected (t : Tail W p) (G : Grammar N A) : Corrected G W p :=
  ⟨p,t,(null_next G W).change (by intro f;simp [sum_append,sum])⟩

theorem Tail.empty (t : Tail W p) : nullable p = false := by
  induction t with
  | zero => rfl
  | term p hp r ne =>
    rw [nullable,inside,sum_map]
    apply sum_zero;intro s;cases s <;> simp [ne]
  | add h k ih ik => rw [nullable,sum_append,← nullable,← nullable,ih,ik];rfl

theorem Corrected.empty (h : Corrected G W p) : nullable p = false := by
  obtain ⟨c,t,e,_⟩ := h
  rw [nullable,sum_append,← nullable,← nullable,t.empty,Bool.xor_false] at e
  exact e

theorem right_deriv (G : Grammar N A) (p : Poly N) (r : List N)
    (ep : nullable p = false) (a : A) (f : List N → Bool) :
    sum (deriv G a (inside [] p r)) f = sum (inside [] (deriv G a p) r) f := by
  have one (s : List N) : sum (step G a (s++r)) f =
      ((s.isEmpty && sum (step G a r) f) ^^ sum (step G a s) (fun u => f (u++r))) := by
    cases s <;> simp [step,sum_map,sum,List.append_assoc]
  simp only [deriv,inside,sum_bind,sum_map,List.nil_append,one,sum_xor,sum_and,
    show sum p List.isEmpty = false from ep,Bool.false_and,Bool.false_xor]

theorem Next.right (h : Next G W p) (r : List N) : Next G W (inside [] p r) := by
  constructor
  · cases r with
    | nil => simpa [inside] using h.1
    | cons i r =>
      rw [nullable,inside,sum_map]
      apply sum_zero;intro s;cases s <;> simp
  intro a
  exact Modulo.trans (.formal (right_deriv G p r h.1 a)) ((h.2 a).surround [] r)

theorem left (G : Grammar N A) (hp : p ∈ W) (x : N) (l r : List N) :
    Next G W (inside (x::l) p r) := by
  constructor
  · simp [nullable,inside,sum_map,sum_zero]
  intro a
  have h : Modulo W p [] := Modulo.row (by simpa using hp)
  have aux (v : Poly N) : Modulo W (v.flatMap (fun t => inside (t++l) p r)) [] := by
    induction v with
    | nil => exact .refl _ _
    | cons t v ih => exact (h.surround (t++l) r).plus ih
  refine Modulo.trans (.formal ?_) (aux (G x a))
  intro f
  simp only [deriv,inside,sum_bind,sum_map,List.cons_append,step,List.append_assoc]
  rw [swap_sum]

theorem from_calls (G : Grammar N A) (ps : List (Poly N)) (sub : ∀ p ∈ ps, p ∈ W)
    (u : List (Use N)) (safe : ∀ t ∈ u, guard t = true) :
    Corrected G W (combine ps u) := by
  induction u with
  | nil => exact (null_next _ _).corrected
  | cons t u ih =>
    apply Corrected.add _ (ih (fun v hv => safe v (by simp [hv])))
    change Corrected G W (inside t.before (ps[t.index]?.getD []) t.after)
    cases e : ps[t.index]? with
    | none => exact (null_next _ _).corrected
    | some p =>
      have m := sub p (List.mem_of_getElem? e)
      cases hl : t.before with
      | cons x l => exact (left G m x l _).corrected
      | nil =>
        have st := safe t (by simp)
        exact (Tail.term p m t.after (by simpa [guard,hl] using st)).corrected G

theorem from_facts (G : Grammar N A) (rs : List (Poly N)) (sub : ∀ p ∈ rs, p ∈ W)
    (base : ∀ p ∈ rs, Next G W p) (u : List (Use N)) : Next G W (combine rs u) := by
  induction u with
  | nil => exact null_next _ _
  | cons t u ih =>
    apply Next.add _ ih
    change Next G W (inside t.before (rs[t.index]?.getD []) t.after)
    cases e : rs[t.index]? with
    | none => exact null_next _ _
    | some p =>
      have m := List.mem_of_getElem? e
      cases t.before with
      | cons x l => exact left G (sub p m) x l _
      | nil => exact (base p m).right _

theorem to_invariant (G : Grammar N A) (rs ps : List (Poly N))
    (base : ∀ p ∈ rs, Next G (rs++ps) p) (h : Guarded rs ps) :
    Invariant G (rs++ps) := by
  intro p hp
  rcases List.mem_append.mp hp with m|m
  · exact (base p m).corrected
  obtain ⟨u,safe,v,eq⟩ := h p m
  refine ((from_calls G ps (fun _ k => List.mem_append_right _ k) u safe).add
    (from_facts G rs (fun _ k => List.mem_append_left _ k) base v).corrected).change ?_
  intro f;rw [sum_append,eq]

end Branch.Adic.Delay

namespace Branch.Adic.Delay
variable {N A : Type} {G : Grammar N A} {W ps rs : List (Poly N)} {p q : Poly N}

theorem included (sub : ∀ p ∈ W, p ∈ ps)
    (m : Modulo W p []) (l : List N) (ne : l ≠ []) :
    Link rs ps (inside l p []) [] := by
  obtain ⟨u,e⟩ := m
  have aux : Link rs ps (u.flatMap fun t =>
      inside (l++t.before) (W[t.index]?.getD []) t.after) [] := by
    apply Link.close
    intro t _
    cases a : W[t.index]? with
    | none => exact Link.refl _ _ _
    | some r =>
      exact Link.call (sub r (List.mem_of_getElem? a)) _ _ (.inl (by simp [ne]))
  apply Link.trans _ aux
  apply Link.formal;intro f
  rw [inside,sum_map,e]
  simp [combine,sum_bind,sum_map,inside,sum,List.append_assoc]

theorem Tail.link (t : Tail W p) (sub : ∀ p ∈ W, p ∈ ps) : Link rs ps p [] := by
  induction t with
  | zero => exact .refl _ _ _
  | term p hp r ne => exact Link.call (sub p hp) [] r (.inr ne)
  | add _ _ ih ik => exact ih.plus ik

theorem replay (G : Grammar N A) (τ : A → N) (abc : List A)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (sub : ∀ p ∈ W, p ∈ ps) (h : Corrected G W p) :
    Link (rows G τ abc ns) ps p [] := by
  obtain ⟨c,t,k⟩ := h
  have a : Link (rows G τ abc ns) ps (p++c) [] := by
    apply (Link.ofMod (unfold_mod G τ abc ns full _ k.1)).trans
    apply Link.close
    intro i _
    simpa [inside] using included (rs := rows G τ abc ns) sub (k.2 i) [τ i] (by simp)
  exact (Link.diff a).trans (t.link sub)

theorem to_guard (G : Grammar N A) (τ : A → N) (abc : List A)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (h : Invariant G W) (m : p ∈ W) : HasGuard (rows G τ abc ns) p := by
  refine ⟨p::W,rfl,Link.done ?_⟩
  intro r hr
  apply replay G τ abc ns full (W := W) (fun _ k => List.mem_cons_of_mem _ k)
  rcases List.mem_cons.mp hr with rfl|k
  · exact h _ m
  · exact h _ k

variable [DecidableEq A]

theorem one_bit (a : A) (abc : List A) (nd : abc.Nodup) (m : a ∈ abc) :
    sum abc (fun b => decide (a = b)) = true := by
  induction abc with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|mem
    · rw [sum,sum_congr bs _ (fun _ => false) (by
        intro y hy;exact decide_eq_false (by intro e;subst y;contradiction)),sum_zero _ _ (by simp)]
      simp
    · have dif : a ≠ b := by intro e;subst b;contradiction
      simp [sum,dif,ih nd' mem]

theorem generators (G : Grammar N A) (abc : List A) (nd : abc.Nodup)
    (all : ∀ a, a ∈ abc) (ns : List N) (W : List (Poly (N ⊕ A))) :
    ∀ p ∈ equations G abc ns, Next (extend G) W p := by
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  constructor
  · exact rel_vanish _ _ (literal G) abc nd all x []
  intro a;apply Modulo.formal;intro f
  have obs (b : A) :
      sum ((extend G x b).map (Sum.inr b :: ·)) (fun s => sum (step (extend G) a s) f) =
      (decide (a = b) && sum (step (extend G) a [x]) f) := by
    by_cases e : b = a
    · subst b
      simp [sum_map,step,
        show extend G (.inr a) a = [[]] by simp [extend],sum]
    · simp [step,sum_map,show extend G (.inr b) a = [] by simp [extend,e],e,Ne.symm e,sum,sum_zero]
  simp only [deriv,rel,rhs,sum_bind,sum,obs,sum_and,one_bit a abc nd (all a),Bool.true_and,
    Bool.xor_self]

theorem exact_criterion (G : Grammar N A) (abc : List A) (nd : abc.Nodup)
    (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ i, i ∈ ns) (p : Poly (N ⊕ A)) :
    HasGuard (equations G abc ns) p ↔ ∃ W, p ∈ W ∧ Invariant (extend G) W := by
  constructor
  · rintro ⟨ps,m,h⟩
    exact ⟨_,List.mem_append_right _ (List.mem_of_mem_head? m),
      to_invariant _ _ ps (generators G abc nd all ns _) h⟩
  · rintro ⟨W,m,h⟩
    exact to_guard _ _ _ _ (cover ns abc full all) h m

end Branch.Adic.Delay
#print axioms Branch.Adic.Delay.exact_criterion
