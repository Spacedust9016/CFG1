import Probes
import Forest

/-! A true, guarded equation which refutes the hypothesis that every
grammar admits a proper splitting family covering all of its variables.
The argument also works for infinite families. -/
namespace Forest
open Branch Branch.Factor Branch.Adic

theorem parity_XT : sem G [[X,T]] = sem G [[T,X]] := by
  rw [sem_single,sem_single]
  funext w
  have e := equal w
  rw [← run_iff G [X,T] (fun v => (forest_bound v 0 1).1),
    ← run_iff G [T,X] (fun v => (forest_bound v 1 0).1)] at e
  unfold lit
  cases a : run G [X,T] w <;> cases b : run G [T,X] w <;> simp [a,b] at e ⊢

theorem cannot_divide {I : Type} {R : I → Poly Bool} (pos : Proper R)
    (x y : Bool) (diff : sem G [[x]] ≠ sem G [[y]]) (s : List I) :
    sem G [[x]] ≠ sem G (times (stack R s) [[y]]) := by
  intro e
  cases s with
  | nil => rw [stack,unitL] at e;exact diff e
  | cons i s =>
    have hit : sem G [[x]] [false] = true := by cases x <;> rfl
    have nul : sem G (stack R (i::s)) [] = false := by
      rw [sem_stack,cat,show sem G (R i) [] = false from pos i,Bool.false_and]
    rw [e,sem_times,cat,nul,Bool.false_and,Bool.false_xor,cat,
      show sem G [[y]] [] = false from rfl,Bool.and_false] at hit
    contradiction

theorem no_proper_family {I : Type} (R : I → Poly Bool)
    (pos : Proper R) (x : Chunk R [[X]]) (t : Chunk R [[T]]) : ¬Splits G R := by
  intro sp
  have seen : sem G (times [[X]] [[T]]) [false,false] = true := by decide
  have ne : sem G [[T]] ≠ sem G [[X]] := by
    intro e
    exact (by decide : sem G [[T]] [false,false] ≠ sem G [[X]] [false,false])
      (congrFun e [false,false])
  rcases expose pos sp [[X]] [[T]] [[T]] [[X]] x t parity_XT _ seen with ⟨s,e⟩|⟨s,e⟩
  · exact cannot_divide pos _ _ ne s e
  · exact cannot_divide pos _ _ (Ne.symm ne) s e

theorem no_atomic_probes : ¬Probes G atom :=
  fun pr => no_proper_family atom proper_atoms (atomic _) (atomic _) (from_probes proper_atoms pr)

theorem still_compresses : HasGuard rs p := by
  exact (guard_iff_check rs p).mpr ⟨plan,verified⟩
end Forest
#print axioms Forest.no_proper_family
#print axioms Forest.still_compresses
