import Dual
import Predict
open Branch
namespace Replay
/- Alphabet b c x z d. S T U are 0 1 2. P Q are 0 1.
   U stands for S T. Both S and P have two alternatives on z.
   D_z S = T + S S, so T = D_z S + S S over GF(2). -/
abbrev A := Fin 5
abbrev I := Fin 3
abbrev J := Fin 2
def source (bad : Bool) : Grammar I A := fun i a =>
  match i.val, a.val with
  | 0, 0 => [[]]
  | 0, 2 => [[2]]
  | 0, 3 => [[1],[0,0]]
  | 1, 1 => [[]]
  | 1, 4 => [[1,0]]
  | 2, 0 => [[1]]
  | 2, 2 => [[2,1]]
  | 2, 3 => [[1,1],if bad then [0,1] else [0,0,1]]
  | _, _ => []

def target : Grammar J A := fun i a =>
  match i.val, a.val with
  | 0, 0 => [[]]
  | 0, 2 => [[0,1]]
  | 0, 3 => [[1],[0,0]]
  | 1, 1 => [[]]
  | 1, 4 => [[1,0]]
  | _, _ => []

def access (i : I) : Expr A :=
  match i.val with
  | 0 => .start
  | 1 => .plus (.take 3 .start) (.seq .start .start)
  | _ => .take 2 .start

def code (i : J) : List A := if i == 0 then [0] else [1]

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
theorem hs (bad : Bool) : Predicts (source bad) := by
  intro i a b
  cases b with
  | none => revert bad i a;decide
  | some b => revert bad i a b;decide

theorem ht : Predicts target := by
  intro i a b
  cases b with
  | none => revert i a;decide
  | some b => revert i a b;decide

def answer (bad : Bool) := Branch.compare (source bad) [0] target [0] [0,1,2] [0,1,2,3,4] access

theorem correct (bad : Bool) :
    answer bad = true ↔ (∀ w, Language (source bad) [0] w ↔ Language target [0] w) :=
  decide_recovered (source bad) [0] target [0] [0,1,2] (by decide)
    [0,1,2,3,4] (by decide) access (by cases bad <;> decide)
    code (by unfold Dual;decide) (predicted _ (hs bad) _) (predicted _ ht _)

theorem equal : ∀ w, Language (source false) [0] w ↔ Language target [0] w :=
  (correct false).mp (by decide)
theorem unequal : ¬∀ w, Language (source true) [0] w ↔ Language target [0] w :=
  fun eq => (show answer true ≠ true by decide) ((correct true).mpr eq)

theorem witness : Language (source true) [0] [2,3,0,1] ∧
    ¬ Language target [0] [2,3,0,1] := by unfold Language; decide

#eval answer false
#eval answer true
#print axioms equal
#print axioms unequal
end Replay
