import Bridge

namespace Branch.Adic
variable {N A : Type}

def planPool (p : Pool N) : Pool (Plan N) where
  atSize n := (p.lists.lists.atSize n).flatMap fun q =>
    ((usesPool p).lists.atSize n).flatMap fun f =>
      ((usesPool p).lists.atSize n).map fun c => ⟨q,f,c⟩
  complete t := by
    obtain ⟨q,hq⟩ := p.lists.lists.complete t.claim
    obtain ⟨f,hf⟩ := (usesPool p).lists.complete t.facts
    obtain ⟨c,hc⟩ := (usesPool p).lists.complete t.calls
    refine ⟨q+f+c,?_⟩
    intro n hn
    exact List.mem_flatMap.mpr ⟨_,hq n (by omega),List.mem_flatMap.mpr
      ⟨_,hf n (by omega),List.mem_map.mpr ⟨_,hc n (by omega),rfl⟩⟩⟩

variable [DecidableEq N]

def found (rs : List (Poly N)) (p : Poly N) (pool : Pool N) (n : Nat) :=
  ((planPool pool).lists.atSize n).any (checkGuard rs p)

theorem found_iff (rs : List (Poly N)) (p : Poly N) (pool : Pool N) :
    (∃ n, found rs p pool n = true) ↔ HasGuard rs p := by
  rw [guard_iff_check]
  simp only [found,List.any_eq_true]
  constructor
  · rintro ⟨_,plans,_,ok⟩; exact ⟨plans,ok⟩
  · rintro ⟨plans,ok⟩
    obtain ⟨k,hk⟩ := (planPool pool).lists.complete plans
    exact ⟨k,plans,hk k (Nat.le_refl _),ok⟩

/-- The unresolved property is local to one pair in one grammar. -/
def Compressible (rs : List (Poly N)) (p : Poly N) :=
  ClosedIdeal rs p → HasGuard rs p

variable [DecidableEq A]

/-- General search with one explicit mathematical hypothesis. Its proof
argument is erased. No bound on the certificate or witness is an input. -/
def decideGuard (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Unique G s) (ht : Unique G t)
    (h : Compressible (equations G abc ns) [embed s,embed t]) :
    Decidable (∀ w, Language G s w ↔ Language G t w) :=
  let pool := finitePool (names ns abc) (cover ns abc full all)
  let rs := equations G abc ns
  let p := [embed (A := A) s,embed t]
  let test := fun n => negative G s t abc n || found rs p pool n
  have same : (∀ w, run G s w = run G t w) ↔ (∀ w, Language G s w ↔ Language G t w) := by
    apply forall_congr';intro w
    rw [← run_iff G s hs,← run_iff G t ht]
    cases run G s w <;> cases run G t w <;> decide
  have e := equivalence G abc nd all ns full s t hs ht
  have halts : ∃ n, test n = true := by
    classical
    by_cases pos : ∀ w, run G s w = run G t w
    · obtain ⟨n,hit⟩ := (found_iff rs p pool).mpr (h (e.mp (same.mp pos)))
      exact ⟨n,by simp [test,hit]⟩
    · obtain ⟨n,hit⟩ := (negative_iff G s t abc all).mpr pos
      exact ⟨n,by simp [test,hit]⟩
  let hit := seek test halts 0 (Nat.zero_le _)
  if no : negative G s t abc hit.val = true then
    isFalse (fun yes => (negative_iff G s t abc all).mp ⟨_,no⟩ (same.mpr yes))
  else isTrue (by
    have yes : found rs p pool hit.val = true :=
      (Bool.or_eq_true_iff.mp hit.property).resolve_left no
    obtain ⟨plans,ok⟩ := (guard_iff_check rs p).mp
      ((found_iff rs p pool).mp ⟨_,yes⟩)
    exact guarded_equivalence G abc nd all ns full s t hs ht plans ok)

theorem compression_of_basis (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Unique G s) (ht : Unique G t)
    (basis : FiniteBasis G) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  intro d
  have eq := (equivalence G abc nd all ns full s t hs ht).mpr d
  have runs (w : List A) : run G s w = run G t w := by
    have e := eq w
    rw [← run_iff G s hs,← run_iff G t ht] at e
    cases e1 : run G s w <;> cases e2 : run G t w <;> simp_all
  obtain ⟨c,ok⟩ := from_basis G s t abc basis runs
  exact from_derivatives G abc all ns full s t c ok

end Branch.Adic
#print axioms Branch.Adic.decideGuard
#print axioms Branch.Adic.compression_of_basis
