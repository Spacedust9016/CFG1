import Reduce

/-! A polynomial equality algorithm for a grammar can be reused for another
presentation. A finite check of the derivative equations certifies the
translation and is enough to transfer the entire decision procedure. -/
namespace Branch
variable {I J A : Type}

structure Test (G : Grammar J A) where
  eq : Poly J → Poly J → Bool
  exactEq : ∀ p q, eq p q = true ↔ sem G p = sem G q

namespace Test
variable {G : Grammar I A} {H : Grammar J A}

theorem languages (d : Test G) (s t : List I) (hs : Unique G s) (ht : Unique G t) :
    d.eq [s] [t] = true ↔ (∀ w, Language G s w ↔ Language G t w) := by
  rw [d.exactEq,sem_single,sem_single]
  simp only [funext_iff,lit,← run_iff G s hs,← run_iff G t ht]
  apply forall_congr';intro w;cases run G s w <;> cases run G t w <;> decide

def validate (d : Test H) (F : Grammar I A) (source : List I) (abc : List A)
    (R : I → Poly J) : Bool :=
  (source.all fun i => !nullable (R i)) &&
  (source.all fun i => abc.all fun a =>
    d.eq (deriv H a (R i)) (subst R (F i a)))

theorem validation (d : Test H) (source : List I) (full : ∀ i, i ∈ source)
    (abc : List A) (all : ∀ a, a ∈ abc) (R : I → Poly J) :
    d.validate G source abc R = true ↔ (∀ i, sem H (R i) [] = false) ∧
      (∀ i a, sem H (deriv H a (R i)) = sem H (subst R (G i a))) := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',d.exactEq]
  exact ⟨fun ⟨b,u⟩ => ⟨fun i => b i (full i),fun i a => u i (full i) a (all a)⟩,
    fun ⟨b,u⟩ => ⟨fun i _ => b i,fun i _ a _ => u i a⟩⟩

theorem transfer (d : Test H) (source : List I) (full : ∀ i, i ∈ source)
    (abc : List A) (all : ∀ a, a ∈ abc) (R : I → Poly J)
    (ok : d.validate G source abc R = true) (p : Poly I) :
    sem H (subst R p) = sem G p := by
  obtain ⟨h0,hr⟩ := (d.validation source full abc all R).mp ok
  have tr := reconstruction G H R h0 (fun i a => (sem_deriv H (R i) a).symm.trans (hr i a))
  funext w;rw [sem_sub];simp only [tr];rfl

/-- Once a translation is verified it works on any new query over G. -/
def pullback (d : Test H) (source : List I) (full : ∀ i, i ∈ source)
    (abc : List A) (all : ∀ a, a ∈ abc) (R : I → Poly J)
    (ok : d.validate G source abc R = true) : Test G where
  eq p q := d.eq (subst R p) (subst R q)
  exactEq p q := by rw [d.exactEq,d.transfer source full abc all R ok p,
    d.transfer source full abc all R ok q]

def replayTest (d : Test H) (F : Grammar I A) (s : List I) (t : List J)
    (source : List I) (abc : List A) (access : I → Expr A) : Bool :=
  let R := fun i => play H t (access i)
  d.eq (stack R s) [t] && d.validate F source abc R

/-- With recovery on the source side, failure is conclusive too. -/
theorem replay_exact (d : Test H) (s : List I) (t : List J)
    (source : List I) (full : ∀ i, i ∈ source) (abc : List A) (all : ∀ a, a ∈ abc)
    (access : I → Expr A) (ha : Recover G s access)
    (hs : Unique G s) (ht : Unique H t) :
    d.replayTest G s t source abc access = true ↔ (∀ w, Language G s w ↔ Language H t w) := by
  have e : lit G s = lit H t ↔ (∀ w, Language G s w ↔ Language H t w) := by
    simp only [funext_iff,lit,← run_iff G s hs,← run_iff H t ht]
    apply forall_congr';intro w;cases run G s w <;> cases run H t w <;> decide
  rw [← e,criterion G s H t access ha]
  simp only [replayTest,Bool.and_eq_true,d.exactEq,sem_single,d.validation source full abc all,Checks]

end Test
end Branch

namespace Expose
open Branch
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def test (B : Body I K) (ops : List K) (nd : ops.Nodup) (full : ∀ k, k ∈ ops)
    (ns : List I) (all : ∀ i, i ∈ ns) (safe : Safe B) : Test (grammar B) :=
  ⟨comparePoly B ops,exact_test B ops nd full ns all safe⟩
end Expose
#print axioms Branch.Test.pullback
#print axioms Branch.Test.replay_exact
#print axioms Expose.test
