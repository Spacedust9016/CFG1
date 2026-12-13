import Recover
namespace Branch
variable {A J X : Type} [DecidableEq J]

/-- The leaf matrix (one-letter coefficients, mod 2) has a left inverse.
    Each row of the inverse is a list of letters to xor. Recursive rules
    may use those very same letters and push any number of children. -/
def Dual (H : Grammar J A) (code : J → List A) :=
  ∀ i j, sum (code i) (fun a => nullable (H j a)) = decide (i = j)

def probes (code : J → List A) : List J → List (List A)
  | [] => [[]]
  | i::s => (code i).flatMap fun a => (probes code s).map (a :: ·)

theorem sum_congr (p : List X) (f g : X → Bool) (e : ∀ t ∈ p, f t = g t) :
    sum p f = sum p g := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [sum,sum,e _ (by simp),ih]
    exact fun u h => e _ (List.mem_cons_of_mem _ h)

theorem sum_and (p : List X) (f : X → Bool) (b : Bool) :
    sum p (fun x => f x && b) = (sum p f && b) := by
  cases b
  · simp [sum_zero]
  · simp

theorem test_stack (H : Grammar J A) (code : J → List A) (dual : Dual H code)
    (s t : List J) (h : s.length ≤ t.length) :
    sum (probes code s) (fun w => run H t w) = decide (s = t) := by
  induction s generalizing t with
  | nil => cases t <;> simp [probes,sum,run]
  | cons i s ih =>
    cases t with
    | nil => simp at h
    | cons j t =>
      have e : s.length ≤ t.length := by simpa using h
      have localEq (a : A) :
          sum (probes code s) (fun w => run H (j::t) (a::w)) =
            (nullable (H j a) && decide (s = t)) := by
        simp only [run,step,sum_map]
        rw [swap_sum]
        unfold nullable
        rw [← sum_and]
        apply sum_congr
        intro u _
        rw [ih _ (by simp;omega)]
        cases u with
        | nil => simp
        | cons x u =>
          have ne : s ≠ x::u ++ t := by
            intro eq
            have := congrArg List.length eq
            simp at this;omega
          simp only [List.cons_append] at ne
          simp [ne]
      simp only [probes,sum_bind,sum_map,localEq,sum_and,dual i j]
      simp

theorem norm_nodup (p : Poly J) : (norm p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons s p ih =>
    change (toggle s (norm p)).Nodup
    unfold toggle;split
    · exact ih.erase _
    · rename_i h;exact List.nodup_cons.mpr ⟨h,ih⟩

theorem unique_bit (s : List J) (p : Poly J) (h : p.Nodup) (e : s ∈ p) :
    sum p (fun t => decide (s = t)) = true := by
  induction p with
  | nil => contradiction
  | cons t p ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp e with rfl|hm
    · have z : sum p (fun u => decide (s = u)) = false := by
        rw [sum_congr p _ (fun _ => false) (by
          intro v hv
          have : s ≠ v := by intro h;subst v;contradiction
          simp [this])]
        exact sum_zero _ _ (fun _ => rfl)
      simp [sum,z]
    · have neq : s ≠ t := by intro eq;subst t;contradiction
      simp [sum,neq,ih nd hm]

theorem shortest (p : Poly J) (e : p ≠ []) :
    ∃ s ∈ p, ∀ t ∈ p, s.length ≤ t.length := by
  induction p with
  | nil => contradiction
  | cons t p ih =>
    by_cases ep : p = []
    · subst p;exact ⟨t,by simp,by simp⟩
    obtain ⟨s,hs,he⟩ := ih ep
    by_cases le : t.length ≤ s.length
    · refine ⟨t,by simp,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact Nat.le_refl _
      · exact Nat.le_trans le (he _ hm)
    · refine ⟨s,by simp [hs],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hm
      · omega
      · exact he _ hm

/-- A shortest uncancelled monomial is detected by probes of its own length.
    This proves independence at every degree from a finite leaf test. -/
theorem dual_faithful (H : Grammar J A) (code : J → List A) (dual : Dual H code) :
    Faithful H := by
  intro p q e
  have zero (w : List A) : sem H (norm (p ++ q)) w = false := by
    unfold sem
    rw [norm_sum,sum_append]
    exact (show (sem H p w ^^ sem H q w) = false by rw [e,Bool.xor_self])
  have vanished : norm (p ++ q) = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨s,hs,le⟩ := shortest _ ne
    have h := sum_zero (probes code s) (sem H (norm (p ++ q))) zero
    unfold sem at h
    rw [swap_sum] at h
    rw [sum_congr _ _ (fun t => decide (s = t))
        (fun t ht => test_stack H code dual s t (le t ht)),
        unique_bit s _ (norm_nodup _) hs] at h
    contradiction
  exact matching (show matchPoly p q = true by rw [matchPoly,vanished];rfl)

theorem decide_recovered {I : Type} [DecidableEq I] (G : Grammar I A) (s : List I)
    (H : Grammar J A) (t : List J) (source : List I) (full : ∀ i, i ∈ source)
    (abc : List A) (all : ∀ a, a ∈ abc) (access : I → Expr A)
    (ok : recoverOK G s source access = true) (code : J → List A)
    (dual : Dual H code) (hs : Unique G s) (ht : Unique H t) :
    compare G s H t source abc access = true ↔ (∀ w, Language G s w ↔ Language H t w) :=
  compare_correct G s H t source full abc all access (rec_ok G s source full access ok)
    (dual_faithful H code dual) hs ht

end Branch
#print axioms Branch.decide_recovered
