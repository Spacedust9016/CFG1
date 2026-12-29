import UnarySharp

open UnarySharp

-- Restate both halves without the Sufficient and Attained abbreviations.
example (n : Nat) (hn : 2 ≤ n) :
    (∀ {V W : Type} (G : Grammar V) (H : Grammar W),
       G.vars.length ≤ n → H.vars.length ≤ n →
       G.Unique G.start → H.Unique H.start →
       (¬∀ k, G.Accepts k ↔ H.Accepts k) →
       ∃ k, k ≤ 3 * 2^(n-2) ∧ ¬(G.Accepts k ↔ H.Accepts k)) ∧
    (∃ G H : Grammar (Fin n),
       G.vars.length = n ∧ H.vars.length = n ∧
       G.Unique G.start ∧ H.Unique H.start ∧
       (∀ k, k < 3 * 2^(n-2) → (G.Accepts k ↔ H.Accepts k)) ∧
       ¬(G.Accepts (3 * 2^(n-2)) ↔ H.Accepts (3 * 2^(n-2)))) :=
  theorem_U n hn

-- Small off-by-one regression cases, checked by ordinary kernel reduction.
example : Sufficient 2 3 := (optimal 2 3 (by decide)).mpr (by decide)
example : ¬ Sufficient 2 2 := fun h => (by decide : ¬3 * 2^(2-2) ≤ 2) ((optimal 2 2 (by decide)).mp h)
example : Attained 4 12 := sharpness (by decide)
example : Attained 10 768 := sharpness (by decide)
example : Attained 30 805306368 := sharpness (by decide)

#print UnarySharp.Sufficient
#print UnarySharp.Attained
#check UnarySharp.theorem_U
#check UnarySharp.optimal
#check UnarySharp.word_cutoff
#print axioms UnarySharp.Grammar.tree_bound
#print axioms UnarySharp.Grammar.window_stable
#print axioms UnarySharp.cutoff
#print axioms UnarySharp.agree_all
#print axioms UnarySharp.distinguishing_word
#print axioms UnarySharp.sharpness
#print axioms UnarySharp.theorem_U
#print axioms UnarySharp.optimal
#print axioms UnarySharp.word_cutoff
