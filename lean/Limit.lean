import Trees
import Dual
/-! On the already verified equivalent pair, recovery is immediate on
    the one-variable side. A comparison by syntactic equality of stack
    polynomials alone returns false. The target is not faithful. -/
namespace Trees
open Branch

def left : Grammar Unit Letter
  | _,a => if a.val == 0 then [[(),()]] else [[]]

def binary (s : List Unit) : List Node := s.map (fun _ => 0)
theorem restriction (s : List Unit) (w : List Letter) : run left s w = run G (binary s) w := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons a w ih =>
    cases s with
    | nil => rfl
    | cons i t =>
      have ea : a = 0 ∨ a = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) a
      rcases ea with rfl|rfl
      · exact congrArg (fun b => b ^^ false) (ih (()::()::t))
      · exact congrArg (fun b => b ^^ false) (ih t)

theorem access_ok : recoverOK left [()] [()] (fun _ => .start) = true := by decide

theorem rejects : Branch.compare left [()] G target [()] abc (fun _ => .start) = false := by
  decide

theorem still_equal : lit left [()] = lit G target := by
  funext w; exact (restriction [()] w).trans (all_words w)

theorem target_not_faithful : ¬Faithful G := by
  intro hf
  let r := fun _ : Unit => Expr.start (A := Letter)
  have ok := (criterion left [()] G target r
    (rec_ok _ _ [()] (by intro a; cases a; simp) _ access_ok)).mp still_equal
  have bad := (samePoly_iff G hf _ _).mpr (ok.2.2 () 0)
  exact (show ¬samePoly (deriv G 0 (play G target (r ())))
    (subst (fun i => play G target (r i)) (left () 0)) = true by decide) bad
end Trees
#print axioms Trees.target_not_faithful
