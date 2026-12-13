import Predict
open Branch
namespace Trees
abbrev Letter := Fin 2
abbrev Node := Fin 4
def abc : List Letter := [(0 : Fin 2), (1 : Fin 2)]
def G : Grammar Node Letter := fun x a => match x.val, a.val with
  | 3, 0 => [[1, 1, 1]]
  | 0, 0 => [[0, 0]]
  | 0, 1 => [[]]
  | 1, 0 => [[3], [2]]
  | 1, 1 => [[]]
  | 2, 1 => [[1]]
  | _, _ => []
def c : Certificate Node Letter where
  rows := [[[0], [1]], [[3], [2], [0, 0]], [[3], [2], [1, 1]], [[3], [2], [0, 1]]]
  plan := fun i a => match i, a.val with
    | 0, 0 => [⟨[], 1, []⟩]
    | 1, 0 => [⟨[], 1, [1]⟩, ⟨[], 2, [1]⟩, ⟨[0], 1, []⟩, ⟨[0], 3, []⟩]
    | 1, 1 => [⟨[], 0, []⟩]
    | 2, 0 => [⟨[], 2, [1]⟩]
    | 3, 0 => [⟨[], 1, [1]⟩, ⟨[], 2, [1]⟩]
    | _, _ => []
def source : List Node := [0]
def target : List Node := [1]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem verified : check G abc source target c = true := by decide
theorem full : ∀ a, a ∈ abc := by decide
theorem all_words : ∀ w, run G source w = run G target w :=
  checked_parity _ _ full _ _ _ verified
theorem languages (h : Unique G source) (k : Unique G target) :
    ∀ w, Language G source w ↔ Language G target w :=
  checked_equivalence _ _ full _ _ _ verified h k
#print axioms languages
set_option maxHeartbeats 3000000 in
theorem lookahead : Predicts G := by
  intro i a b; cases b with
  | none => revert i a; decide
  | some b => revert i a b; decide
theorem equivalent : ∀ w, Language G source w ↔ Language G target w :=
  languages (predicted G lookahead source) (predicted G lookahead target)
#print axioms equivalent
end Trees

namespace Trees
def mutant : Grammar Node Letter := fun i a =>
  if i == 3 && a == 0 then [[1,1]] else G i a
theorem mutant_inequivalent : ¬ (∀ w, Language mutant source w ↔ Language mutant target w) :=
  different mutant source target [0,0,1,1] (by decide)
#print axioms mutant_inequivalent
end Trees
