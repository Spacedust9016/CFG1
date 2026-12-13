import Adjoin
import Predict

/-! A Boolean evaluation separates the ordinary ideal of the grammar
equations from its closure, even for deterministic binary branching.
The single missing identity has a finite derivative certificate. -/
namespace Branch.Adic
variable {N : Type}

/-- A scalar solution of all the equations annihilates every formal
two-sided consequence of the equations. -/
theorem model (rs : List (Poly N)) (v : N → Bool)
    (ok : ∀ p ∈ rs, sum p (fun t => t.all v) = false)
    (p : Poly N) (h : Modulo rs p []) : sum p (fun t => t.all v) = false := by
  obtain ⟨u,hu⟩ := h
  rw [hu,sum,Bool.false_xor,combine,sum_bind]
  apply sum_zero
  intro t
  cases e : rs[t.index]? with
  | none => rfl
  | some r =>
    have z := ok r (List.mem_of_getElem? e)
    simp only [Option.getD_some,inside,sum_map,List.all_append]
    cases hl : t.before.all v <;> cases hr : t.after.all v <;> simp [sum_zero,z]

namespace Strict
def G (i a : Bool) : Poly Bool := if a then [[i,i]] else [[]]
def both := [false,true]
theorem full : ∀ b, b ∈ both := by decide

theorem deterministic : Predicts G := by
  intro i a b
  apply Nat.le_trans (List.length_filter_le _ _)
  cases a <;> decide +revert

def cert : Certificate Bool Bool :=
  ⟨[[[false],[true]]],fun _ a =>
    if a then [⟨[],0,[false]⟩,⟨[true],0,[]⟩] else []⟩

theorem equal : ∀ w, Language G [false] w ↔ Language G [true] w :=
  checked_equivalence G both full [false] [true] cert (by decide)
    (predicted G deterministic _) (predicted G deterministic _)

def rs := equations G both both
def p : Poly (Bool ⊕ Bool) := [embed [false],embed [true]]

theorem in_closure : ClosedIdeal rs p :=
  (equivalence G both (by decide) full both full [false] [true]
    (predicted G deterministic _) (predicted G deterministic _)).mp equal

/-- Both the internal-node letter and Y map to 1, while X and the leaf
letter map to 0. The equations X = aXX + b, Y = aYY + b both hold. -/
def val : Bool ⊕ Bool → Bool := Sum.elim id id

theorem outside : ¬Modulo rs p [] := by
  intro h
  have good : (rs.all fun r => !(sum r (fun t => t.all val))) = true := by decide
  simp only [List.all_eq_true,Bool.not_eq_true'] at good
  exact (show sum p (fun t => t.all val) ≠ false by decide) (model rs val good p h)

theorem strict : (∀ n, Approx rs p n) ∧ ¬Modulo rs p [] := ⟨in_closure,outside⟩
end Strict
end Branch.Adic
#print axioms Branch.Adic.Strict.strict
