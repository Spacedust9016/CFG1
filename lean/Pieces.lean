import Cancel

/-! A finite family of stack polynomials serves as factors. A derivative
of a pair of factors may split into several pairs of products. We only
require each pair to preserve the comparison with its two pending tails.
See Probes.lean for a sufficient test using finite XORs of letters. -/
namespace Branch.Factor
variable {N I A : Type}
abbrev Pair (N : Type) := Poly N × Poly N

def Chunk (R : I → Poly N) (p : Poly N) := p = [] ∨ ∃ s, p = stack R s
def Head (R : I → Poly N) (p : Poly N) := p = [] ∨ ∃ i, p = R i

def Proper (R : I → Poly N) := ∀ i, nullable (R i) = false

def Tails (G : Grammar N A) (p q r s : Poly N) :=
  ∀ u v, sem G (times p u) = sem G (times q v) →
    sem G (times r u) = sem G (times s v)

structure Parts (G : Grammar N A) (R : I → Poly N) (p q : Poly N)
    (a : A) (z : List (Pair N)) : Prop where
  lhs : ∀ f, sum (deriv G a p) f = sum z (fun b => sum b.1 f)
  rhs : ∀ f, sum (deriv G a q) f = sum z (fun b => sum b.2 f)
  good : ∀ b ∈ z, Chunk R b.1 ∧ Chunk R b.2 ∧ Tails G p q b.1 b.2

def Splits (G : Grammar N A) (R : I → Poly N) :=
  ∀ p q, Head R p → Head R q → ∀ a, ∃ z, Parts G R p q a z

theorem unitL (p : Poly N) : times [[]] p = p := by simp [times]
theorem unitR (p : Poly N) : times p [[]] = p := by simp [times]
theorem zeroR (p : Poly N) : times p [] = [] := by
  induction p <;> simp_all [times]

theorem Chunk.append {R : I → Poly N} {p : Poly N} (h : Chunk R p) (s : List I) :
    Chunk R (times p (stack R s)) := by
  rcases h with rfl|⟨v,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨v++s,(stack_append _ _ _).symm⟩

theorem Chunk.front {R : I → Poly N} {p : Poly N} (h : Chunk R p)
    (ne : p ≠ [[]]) : ∃ h t, Head R h ∧ p = times h (stack R t) := by
  rcases h with rfl|⟨s,rfl⟩
  · exact ⟨[],[],.inl rfl,rfl⟩
  · cases s with
    | nil => exact False.elim (ne rfl)
    | cons i s => exact ⟨R i,s,.inr ⟨i,rfl⟩,rfl⟩

theorem Head.null {R : I → Poly N} {p : Poly N} (h : Head R p) (pos : Proper R) :
    nullable p = false := by
  rcases h with rfl|⟨i,rfl⟩
  · rfl
  · exact pos i

theorem Chunk.eps (G : Grammar N A) {R : I → Poly N} {p : Poly N} (h : Chunk R p)
    (pos : Proper R) (ne : p ≠ [[]]) : sem G p [] = false := by
  obtain ⟨x,t,hx,rfl⟩ := h.front ne
  have zero : sem G x [] = false := hx.null pos
  rw [sem_times,cat,zero,Bool.false_and]

theorem deriv_mul (G : Grammar N A) (p q : Poly N) (a : A) (f : List N → Bool)
    (h : nullable p = false) :
    sum (deriv G a (times p q)) f = sum (times (deriv G a p) q) f := by
  have aux (s : List N) :
      sum q (fun t => sum (step G a (s++t)) f) =
      (sum (step G a s) (fun u => sum q (fun t => f (u++t))) ^^
        (s.isEmpty && sum (deriv G a q) f)) := by
    cases s with
    | nil => simp [step,deriv,sum_bind,sum]
    | cons i s =>
      simp only [List.cons_append,step,sum_map,List.append_assoc,List.isEmpty_cons,
        Bool.false_and,Bool.xor_false]
      rw [swap_sum]
  unfold deriv
  rw [sum_bind,sum_times,sum_times,sum_bind]
  simp only [aux,sum_xor,sum_and,show sum p List.isEmpty = false from h,
    Bool.false_and,Bool.xor_false]

theorem lift_one (G : Grammar N A) (p q : Poly N) (a : A) (z : List (Pair N))
    (π : Pair N → Poly N) (h : nullable p = false)
    (e : ∀ f, sum (deriv G a p) f = sum z (fun t => sum (π t) f))
    (f : List N → Bool) :
    sum (deriv G a (times p q)) f = sum z (fun t => sum (times (π t) q) f) := by
  simp only [deriv_mul G p q a f h,sum_times,e]

theorem lifted {G : Grammar N A} {R : I → Poly N} (pos : Proper R) (sp : Splits G R)
    {p q : Poly N} (hp : Chunk R p) (hq : Chunk R q) (np : p ≠ [[]]) (nq : q ≠ [[]])
    (a : A) : ∃ z, Parts G R p q a z := by
  obtain ⟨x,l,hx,rfl⟩ := hp.front np
  obtain ⟨y,r,hy,rfl⟩ := hq.front nq
  obtain ⟨z,h⟩ := sp x y hx hy a
  let grow := fun b : Pair N => (times b.1 (stack R l),times b.2 (stack R r))
  refine ⟨z.map grow,?_,?_,?_⟩
  · intro f;rw [sum_map];exact lift_one G _ _ _ z Prod.fst (hx.null pos) h.lhs f
  · intro f;rw [sum_map];exact lift_one G _ _ _ z Prod.snd (hy.null pos) h.rhs f
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hl,hr,e⟩ := h.good c hc
    refine ⟨hl.append _,hr.append _,?_⟩
    intro u v eq
    simp only [grow,times_assoc] at eq ⊢
    exact e _ _ eq

theorem hit {X : Type} {z : List X} {f : X → Bool} (h : sum z f = true) :
    ∃ x ∈ z, f x = true := by
  induction z with
  | nil => contradiction
  | cons b z ih =>
    cases e : f b with
    | true => exact ⟨b,by simp,e⟩
    | false =>
      rw [sum,e,Bool.false_xor] at h
      obtain ⟨x,hx,t⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,t⟩

/-- Follow an accepting coefficient until one of the original factors
has been consumed. Each successful step shortens the witness word. -/
theorem expose {G : Grammar N A} {R : I → Poly N} (pos : Proper R) (sp : Splits G R)
    (p q u v : Poly N) (hp : Chunk R p) (hq : Chunk R q)
    (e : sem G (times p u) = sem G (times q v)) (w : List A)
    (hw : sem G (times p u) w = true) :
    (∃ s, sem G u = sem G (times (stack R s) v)) ∨
    (∃ t, sem G v = sem G (times (stack R t) u)) := by
  induction w generalizing p q with
  | nil =>
    have ep : p = [[]] := by
      apply Classical.byContradiction;intro ne
      rw [sem_times,cat,hp.eps G pos ne,Bool.false_and] at hw; contradiction
    subst p; rw [unitL] at e
    rcases hq with rfl|⟨s,rfl⟩
    · rw [unitL,e] at hw;contradiction
    · exact .inl ⟨s,e⟩
  | cons a w ih =>
    by_cases np : p = [[]]
    · subst p; rw [unitL] at e
      rcases hq with rfl|⟨s,rfl⟩
      · rw [unitL,e] at hw;contradiction
      · exact .inl ⟨s,e⟩
    by_cases nq : q = [[]]
    · subst q;rw [unitL] at e
      rcases hp with rfl|⟨s,rfl⟩
      · contradiction
      · exact .inr ⟨s,e.symm⟩
    obtain ⟨z,h⟩ := lifted pos sp hp hq np nq a
    have yes := lift_one G p u a z Prod.fst (hp.eps G pos np) h.lhs (fun t => run G t w)
    change sem G (deriv G a (times p u)) w = _ at yes
    rw [sem_deriv,dx,hw] at yes
    obtain ⟨b,hb,ok⟩ := hit yes.symm
    obtain ⟨hl,hr,he⟩ := h.good b hb
    exact ih _ _ hl hr (he u v e) ok
end Branch.Factor
#print axioms Branch.Factor.expose
