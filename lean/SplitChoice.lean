import Quotient
import Predict

/-! X and Y make mutually recursive binary calls. On one input the right
grammar factors Y into three disjoint alternatives. That changes its
polynomial presentation and defeats the old syntactic replay test. -/
namespace SplitChoice
open Branch Expose Expose.Letter Expose.Node

abbrev K := Fin 4
abbrev A := Letter Bool K
abbrev L := Fin 3
abbrev R := Fin 6

def abc : List A := [up,down,exit false,exit true,extra 0,extra 1,extra 2,extra 3]
theorem covers (a : A) : a ∈ abc := by
  cases a with
  | exit b => cases b <;> decide
  | extra k => revert k;decide
  | _ => decide

def B (i : Bool) (a : K) : Poly (Node Bool K) :=
  match i,a.val with
  | false,0 => [[var true,var false]]
  | true,0 => [[var false,var true]]
  | false,1 => [[var true]]
  | false,2 => [[D]]
  | false,3 => [[var true]]
  | _,_ => []

theorem safe : Safe B := by
  intro i k t h
  unfold B at h
  split at h <;> simp at h <;> subst t <;> simp [U,D]

def base := test B [0,1,2,3] (by decide) (by decide) [false,true] (by decide) safe

def left (bad : Bool) : Grammar L A := fun i a =>
  match i.val,a with
  | 0,up => [[0,2]]
  | 1,up => [[1,2]]
  | 0,exit false | 1,exit true | 2,down => [[]]
  | 0,extra k =>
    match k.val with
    | 0 => [[1,0]]
    | 1 => [[1]]
    | 2 => [[2]]
    | _ => if bad then [[0]] else [[1]]
  | 1,extra k => if k == 0 then [[0,1]] else []
  | _,_ => []

def right : Grammar R A := fun i a =>
  match i.val,a with
  | 0,up => [[0,2]]
  | 1,up | 3,up => [[1,2]]
  | 0,exit false | 1,exit true | 2,down | 4,exit true => [[]]
  | 0,extra k =>
    match k.val with
    | 0 => [[1,0]]
    | 1 => [[1]]
    | 2 => [[2]]
    | _ => [[3],[4],[5]]
  | 1,extra k | 5,extra k => if k == 0 then [[0,1]] else []
  | _,_ => []

def translate (i : R) : Poly (Node Bool K) :=
  match i.val with
  | 0 => [[var false]]
  | 1 => [[var true]]
  | 2 => [[D]]
  | 3 => [[U,var true,D]]
  | 4 => [[tag (exit true)]]
  | _ => [[tag (extra 0),var false,var true]]

def access (i : L) : Expr A :=
  match i.val with
  | 0 => .start
  | 1 => .take (extra 1) .start
  | _ => .take (extra 2) .start

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
def nodes : List R := [0,1,2,3,4,5]
theorem valid : base.validate right nodes abc translate = true := by decide

def transported : Test right :=
  base.pullback nodes (by decide) abc covers translate valid

theorem hl (bad : Bool) : Predicts (left bad) := by
  intro i a b
  apply Nat.le_trans (List.length_filter_le _ _)
  cases a with
  | exit j => revert bad i j;decide
  | extra k => revert bad i k;decide
  | _ => revert bad i;decide

theorem hr : Predicts right := by
  intro i a b
  have h : (nodes.all fun j => abc.all fun c => (none :: abc.map some).all fun t =>
      decide (((right j c).filter (viable right t)).length ≤ 1)) = true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  apply h i ((by decide : ∀ j : R, j ∈ nodes) i) a (covers a)
  cases b with
  | none => simp
  | some b => simp [covers b]

def answer (bad : Bool) := transported.replayTest (left bad) [0] [0] [0,1,2] abc access

theorem correct (bad : Bool) :
    answer bad = true ↔ (∀ w, Language (left bad) [0] w ↔ Language right [0] w) :=
  transported.replay_exact [0] [0] [0,1,2] (by decide) abc covers access
    (rec_ok _ _ [0,1,2] (by decide) _ (by cases bad <;> decide))
    (predicted _ (hl bad) _) (predicted _ hr _)

theorem equal : ∀ w, Language (left false) [0] w ↔ Language right [0] w :=
  (correct false).mp (by decide)

theorem old_fails : Branch.compare (left false) [0] right [0] [0,1,2] abc access = false := by
  decide

theorem unequal : ¬∀ w, Language (left true) [0] w ↔ Language right [0] w :=
  fun eq => (show answer true ≠ true by decide) ((correct true).mpr eq)

theorem witness : Language (left true) [0] [extra 3,exit false] ∧
    ¬Language right [0] [extra 3,exit false] := by unfold Language;decide

#eval answer false
#eval answer true
end SplitChoice
#print axioms SplitChoice.equal
#print axioms SplitChoice.unequal
