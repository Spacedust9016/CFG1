import Closure

/-! Lift an arbitrary grammar without changing its input alphabet or
any of its old derivation counts. The only additions are one-letter
nonterminals used in writing down the defining polynomial equations. -/
namespace Branch.Adic
variable {N A : Type} [DecidableEq A]

def embed (s : List N) : List (N ⊕ A) := s.map Sum.inl

def extend (G : Grammar N A) : Grammar (N ⊕ A) A
  | .inl i,a => (G i a).map embed
  | .inr b,a => if b = a then [[]] else []

theorem literal (G : Grammar N A) : Literal (extend G) Sum.inr := by
  intro a b s w
  by_cases e : a = b <;> simp [extend,e,step,run,sum]

theorem preserves (G : Grammar N A) (s : List N) (w : List A) :
    count (extend G) (embed s) w = count G s w := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons a w ih =>
    cases s with
    | nil => rfl
    | cons i s =>
      have e (x : List N) :
          count (extend G) (embed x ++ embed s) w = count G (x ++ s) w := by
        simpa [embed] using ih (x ++ s)
      change count (extend G) (.inl i :: embed s) (a::w) = _
      simp [count,step,extend,List.map_map,Function.comp_def,e]

theorem unique (G : Grammar N A) (s : List N) (hs : Unique G s) :
    Unique (extend G) (embed s) := by
  intro w;rw [preserves];exact hs w

def names (ns : List N) (abc : List A) : List (N ⊕ A) :=
  ns.map Sum.inl ++ abc.map Sum.inr

omit [DecidableEq A] in
theorem cover (ns : List N) (abc : List A) (full : ∀ i, i ∈ ns) (all : ∀ a, a ∈ abc) :
    ∀ i, i ∈ names ns abc := by
  intro i;cases i <;> simp [names,full,all]

def equations (G : Grammar N A) (abc : List A) (ns : List N) :=
  rows (extend G) Sum.inr abc (names ns abc)

theorem correspondence (G : Grammar N A) (s t : List N) (hs : Unique G s) (ht : Unique G t)
    (w : List A) : (Language G s w ↔ Language G t w) ↔
      sem (extend G) [embed s,embed t] w = false := by
  have e (u : List N) : run (extend G) (embed u) w = run G u w := by
    rw [run_parity,run_parity,preserves]
  rw [← run_iff G s hs,← run_iff G t ht]
  simp only [sem,sum,e]
  cases run G s w <;> cases run G t w <;> decide

theorem short_equivalence (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Unique G s) (ht : Unique G t) (n : Nat) :
    (∀ w : List A, w.length < n → (Language G s w ↔ Language G t w)) ↔
    Approx (equations G abc ns) [embed s,embed t] n := by
  unfold equations
  rw [← finite_depth _ _ (literal G) abc nd all _ (cover ns abc full all)]
  simp only [correspondence G s t hs ht]

theorem equivalence (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Unique G s) (ht : Unique G t) :
    (∀ w, Language G s w ↔ Language G t w) ↔
    ClosedIdeal (equations G abc ns) [embed s,embed t] := by
  unfold equations
  rw [← kernel_closure _ _ (literal G) abc nd all _ (cover ns abc full all)]
  exact forall_congr' (correspondence G s t hs ht)

end Branch.Adic
#print axioms Branch.Adic.preserves
#print axioms Branch.Adic.short_equivalence
#print axioms Branch.Adic.equivalence
