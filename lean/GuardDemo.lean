import Guard
open Branch Branch.Adic
namespace GeneratedForest
abbrev N := Fin 2
abbrev A := Fin 2
def ns : List N := [0, 1]
def abc : List A := [0, 1]
def G : Grammar N A := fun i a => match i.val, a.val with
  | 0, 0 => [[], [0]]
  | 0, 1 => [[1, 1], [1, 1, 0]]
  | 1, 0 => [[]]
  | 1, 1 => [[1, 1]]
  | _, _ => []
def s : List N := [0, 1]
def t : List N := [1, 0]
def plans : List (Plan (N ⊕ A)) := [
  ⟨[embed s,embed t],
   [⟨[], 0, [.inl 0]⟩, ⟨[], 1, [.inl 0]⟩, ⟨[], 1, [.inl 0, .inl 0]⟩, ⟨[.inl 0], 0, []⟩, ⟨[.inl 0], 1, []⟩, ⟨[.inl 0], 1, [.inl 0]⟩],
   [⟨[], 0, [.inl 0]⟩]⟩]
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem verified : checkGuard (equations G abc ns) [embed s,embed t] plans = true := by decide
theorem parity : ∀ w, run G s w = run G t w := by
  obtain ⟨g,mem⟩ := checked_guard _ _ _ verified
  have h := (kernel_closure _ _ (literal G) abc (by decide) (by decide)
    (names ns abc) (cover ns abc (by decide) (by decide)) [embed s,embed t]).mpr (g.deep _ mem)
  intro w
  have z := h w
  simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z
  rw [run_parity,run_parity]
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z
theorem languages (a : Unique G s) (b : Unique G t) :
    ∀ w, Language G s w ↔ Language G t w :=
  guarded_equivalence G abc (by decide) (by decide) ns (by decide) s t a b plans verified
#print axioms parity
#print axioms languages
end GeneratedForest

open Branch Branch.Adic
namespace GeneratedTrees
abbrev N := Fin 4
abbrev A := Fin 2
def ns : List N := [0, 1, 2, 3]
def abc : List A := [0, 1]
def G : Grammar N A := fun i a => match i.val, a.val with
  | 0, 0 => [[0, 0]]
  | 0, 1 => [[]]
  | 1, 0 => [[2], [3]]
  | 1, 1 => [[]]
  | 2, 1 => [[1]]
  | 3, 0 => [[1, 1, 1]]
  | _, _ => []
def s : List N := [0]
def t : List N := [1]
def plans : List (Plan (N ⊕ A)) := [
  ⟨[embed s,embed t],
   [⟨[], 0, []⟩, ⟨[], 1, []⟩],
   [⟨[.inr 0], 1, []⟩]⟩,
  ⟨[[.inl 2], [.inl 3], [.inl 0, .inl 0]],
   [⟨[], 1, [.inl 1]⟩, ⟨[], 2, []⟩, ⟨[], 3, []⟩],
   [⟨[], 0, [.inl 1]⟩, ⟨[], 2, [.inl 1, .inl 1]⟩, ⟨[.inl 0], 0, []⟩, ⟨[.inr 0], 3, []⟩, ⟨[.inr 0], 4, []⟩, ⟨[.inr 0, .inl 0], 5, []⟩]⟩,
  ⟨[[.inr 0, .inl 0], [.inr 0, .inl 1]],
   [],
   [⟨[.inr 0], 0, []⟩]⟩,
  ⟨[[.inl 2, .inl 0], [.inl 2, .inl 1]],
   [],
   [⟨[.inl 2], 0, []⟩]⟩,
  ⟨[[.inl 0, .inl 2], [.inl 0, .inl 3], [.inl 2, .inl 0], [.inl 3, .inl 1]],
   [],
   [⟨[], 1, [.inl 1]⟩, ⟨[.inl 0], 6, []⟩, ⟨[.inl 2], 0, []⟩]⟩,
  ⟨[[.inl 2], [.inl 3], [.inl 1, .inl 1]],
   [⟨[], 1, [.inl 1]⟩, ⟨[], 2, []⟩, ⟨[], 3, []⟩],
   [⟨[], 2, [.inl 1, .inl 1]⟩, ⟨[.inr 0], 3, []⟩, ⟨[.inr 0], 4, []⟩, ⟨[.inr 0, .inl 0], 5, []⟩]⟩,
  ⟨[[.inl 2], [.inl 3], [.inl 0, .inl 1]],
   [⟨[], 1, [.inl 1]⟩, ⟨[], 2, []⟩, ⟨[], 3, []⟩],
   [⟨[], 0, [.inl 1]⟩, ⟨[], 2, [.inl 1, .inl 1]⟩, ⟨[.inr 0], 3, []⟩, ⟨[.inr 0], 4, []⟩, ⟨[.inr 0, .inl 0], 5, []⟩]⟩]
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem verified : checkGuard (equations G abc ns) [embed s,embed t] plans = true := by decide
theorem parity : ∀ w, run G s w = run G t w := by
  obtain ⟨g,mem⟩ := checked_guard _ _ _ verified
  have h := (kernel_closure _ _ (literal G) abc (by decide) (by decide)
    (names ns abc) (cover ns abc (by decide) (by decide)) [embed s,embed t]).mpr (g.deep _ mem)
  intro w
  have z := h w
  simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z
  rw [run_parity,run_parity]
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z
theorem languages (a : Unique G s) (b : Unique G t) :
    ∀ w, Language G s w ↔ Language G t w :=
  guarded_equivalence G abc (by decide) (by decide) ns (by decide) s t a b plans verified
#print axioms parity
#print axioms languages
end GeneratedTrees
