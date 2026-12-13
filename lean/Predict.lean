import Branch
namespace Branch
variable {N A : Type}

/-- A pushed stack can be ruled out if its first node cannot read the
    next letter. Empty pushes conservatively allow any following suffix. -/
def viable (G : Grammar N A) (next : Option A) : List N → Bool
  | [] => true
  | i::_ => match next with
    | none => false
    | some a => !(G i a).isEmpty

def Predicts (G : Grammar N A) := ∀ i a b, ((G i a).filter (viable G b)).length ≤ 1

theorem viable_bound (G : Grammar N A) (w : List A) (r : List N)
    (h : ∀ s, count G s w ≤ 1) (options : Poly N) :
    ((options.map (fun t => count G (t ++ r) w)).sum) ≤
      (options.filter (viable G w.head?)).length := by
  induction options with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    split
    · rw [List.length_cons]
      have := h (t ++ r)
      omega
    · rename_i e
      have z : count G (t ++ r) w = 0 := by
        cases t with
        | nil => contradiction
        | cons i t =>
          cases w with
          | nil => rfl
          | cons a w =>
            have ez : G i a = [] := by simpa [viable] using e
            simp [count,step,ez]
      rw [z,Nat.zero_add]
      exact ih

theorem predicted (G : Grammar N A) (hyp : Predicts G) (s : List N) : Unique G s := by
  intro w
  induction w generalizing s with
  | nil => cases s <;> simp [count]
  | cons a w ih =>
    cases s with
    | nil => exact Nat.zero_le _
    | cons i r =>
      rw [count,step,List.map_map]
      exact Nat.le_trans (viable_bound G w r ih (G i a)) (hyp i a w.head?)

/-- Equivalent parse parity is not required to refute equality.
    A witness can be checked with natural counts for any grammar. -/
theorem different (G : Grammar N A) (s t : List N) (w : List A)
    (h : decide (count G s w > 0) ≠ decide (count G t w > 0)) :
    ¬ (∀ v, Language G s v ↔ Language G t v) := by
  intro eq
  apply h
  exact decide_eq_decide.mpr (eq w)

end Branch
#print axioms Branch.predicted
