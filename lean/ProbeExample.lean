import ProbeCheck
/-! On a, both starts choose between two recursive alternatives. The
probe a+b removes the alternative also present on b. The remaining
symbols consume z, l, r. The two starts use different stack layouts. -/
namespace ProbeExample
open Branch Branch.Factor Branch.Adic
abbrev N := Fin 6
abbrev A := Fin 5

def G (bad : Bool) : Grammar N A := fun x a =>
  match x.val,a.val with
  | 0,0 => [[2,0],[3,0,0]]
  | 0,1 => [[3,0,0]]
  | 1,0 => [[4],if bad then [5] else [5,1]]
  | 1,1 => [if bad then [5] else [5,1]]
  | 0,2 | 1,2 => [[]]
  | 2,3 | 3,4 => [[]]
  | 4,3 | 5,4 => [[1]]
  | _,_ => []

def ns : List N := [0,1,2,3,4,5]
def abc : List A := [0,1,2,3,4]
def code : Code N A := fun _ _ a => if a == 0 then [[0,1],[1]] else [[a]]
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem tested (bad : Bool) : checkCode (G bad) ns abc code = true := by
  cases bad <;> decide

theorem branching (bad : Bool) : ¬Simple (G bad) :=
  fun h => (by decide : ¬(G false 0 0).length ≤ 1) (h 0 0)

theorem no_change_fails : checkCode (G false) ns abc (fun _ _ a => [[a]]) = false := by
  decide

theorem predictable (bad : Bool) : Predicts (G bad) := by
  intro i a b
  cases b with
  | none => revert bad i a;decide
  | some b => revert bad i a b;decide

theorem every_pair (bad : Bool) (s t : List N) :
    Compressible (equations (G bad) abc ns) [embed s,embed t] :=
  checked_compression _ ns (by decide) abc (by decide) (by decide) code (tested bad) s t

def cert : Certificate N A where
  rows := [[[0],[1]],[[2,0],[4]],[[3,0,0],[5,1]]]
  plan i a := match i,a.val with
    | 0,0 => [⟨[],1,[]⟩,⟨[],2,[]⟩]
    | 0,1 => [⟨[],2,[]⟩]
    | 1,3 => [⟨[],0,[]⟩]
    | 2,4 => [⟨[],0,[0]⟩,⟨[1],0,[]⟩]
    | _,_ => []

theorem verified : check (G false) abc [0] [1] cert = true := by decide

theorem equal : ∀ w, Language (G false) [0] w ↔ Language (G false) [1] w :=
  checked_equivalence _ abc (by decide) [0] [1] cert verified
    (predicted _ (predictable false) _) (predicted _ (predictable false) _)

theorem compressed :
    ∃ ps : List (Poly (N ⊕ A)), ps.head? = some [embed [0],embed [1]] ∧
      Guarded (equations (G false) abc ns) ps ∧ ps.length = 3 := by
  obtain ⟨h,k⟩ := lift_guarded _ abc (by decide) ns (by decide) [0] [1] cert verified
  exact ⟨_,h,k,rfl⟩

theorem mutant : ¬∀ w, Language (G true) [0] w ↔ Language (G true) [1] w :=
  different _ _ _ [1,4,2] (by decide)
#eval checkCode (G false) ns abc code
#eval check (G false) abc [0] [1] cert
end ProbeExample
#print axioms ProbeExample.every_pair
#print axioms ProbeExample.equal
#print axioms ProbeExample.mutant
