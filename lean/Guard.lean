import Adjoin

/-! A finite certificate of membership in the degree closure. Every
recursive use must gain a symbol, on either side. The proof works
entirely in the free algebra until the last step. -/
namespace Branch

variable {N A : Type}

theorem Modulo.surround {rows : List (Poly N)} {p q : Poly N}
    (h : Modulo rows p q) (l r : List N) :
    Modulo rows (inside l p r) (inside l q r) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.map fun t => ⟨l ++ t.before,t.index,t.after ++ r⟩,?_⟩
  intro f
  rw [inside,inside,sum_map,sum_map,hu]
  simp [combine,List.flatMap_map,sum_bind,inside,sum_map,List.append_assoc]

namespace Adic
def guard (t : Use N) : Bool := !(t.before.isEmpty && t.after.isEmpty)

def Guarded (rs ps : List (Poly N)) :=
  ∀ p ∈ ps, ∃ u : List (Use N), (∀ t ∈ u, guard t = true) ∧ Modulo rs p (combine ps u)

theorem guarded_step (rs ps : List (Poly N)) (n : Nat)
    (h : ∀ p ∈ ps, Approx rs p n)
    (u : List (Use N)) (safe : ∀ t ∈ u, guard t = true) :
    Approx rs (combine ps u) (n+1) := by
  induction u with
  | nil => exact ⟨[],.refl _ _,by simp⟩
  | cons t u ih =>
    apply approx_sum _ _ _ _ _ (ih (fun a ha => safe a (List.mem_cons_of_mem _ ha)))
    change Approx rs (inside t.before (ps[t.index]?.getD []) t.after) (n+1)
    cases e : ps[t.index]? with
    | none => exact ⟨[],.refl _ _,by simp⟩
    | some p =>
      obtain ⟨q,d,le⟩ := h p (List.mem_of_getElem? e)
      refine ⟨_,d.surround t.before t.after,?_⟩
      intro s hs
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
      have ht := safe t (by simp)
      have inc : 0 < t.before.length + t.after.length := by
        cases hl : t.before <;> cases hr : t.after <;> simp [guard,hl,hr] at ht ⊢ <;> omega
      have := le a ha
      simp only [List.length_append];omega

theorem Guarded.deep {rs ps : List (Poly N)} (h : Guarded rs ps)
    (p : Poly N) (hp : p ∈ ps) : ClosedIdeal rs p := by
  intro n
  induction n generalizing p with
  | zero => exact ⟨p,.refl _ _,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u,safe,mod⟩ := h p hp
    obtain ⟨q,d,le⟩ := guarded_step rs ps n ih u safe
    exact ⟨q,mod.trans d,le⟩

theorem Guarded.valid {rs ps : List (Poly N)} (h : Guarded rs ps)
    (G : Grammar N A) (ok : ∀ r ∈ rs, Vanish G r) (p : Poly N) (hp : p ∈ ps) : Vanish G p :=
  fun w => short_of_deep G rs p ok _ (h.deep p hp (w.length+1)) w (Nat.lt_succ_self _)

structure Plan (N : Type) where
  claim : Poly N
  facts : List (Use N)
  calls : List (Use N)
  deriving Repr

def checkGuard [DecidableEq N] (rs : List (Poly N)) (p : Poly N) (plans : List (Plan N)) :=
  let ps := plans.map Plan.claim
  ps.head? == some p &&
  plans.all fun t => t.calls.all guard &&
    matchPoly t.claim (combine ps t.calls ++ combine rs t.facts)

theorem checked_guard [DecidableEq N] (rs : List (Poly N)) (p : Poly N)
    (plans : List (Plan N)) (ok : checkGuard rs p plans = true) :
    Guarded rs (plans.map Plan.claim) ∧ p ∈ plans.map Plan.claim := by
  simp only [checkGuard,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  refine ⟨?_,List.mem_of_mem_head? (by rw [ok.1];rfl)⟩
  intro q hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  obtain ⟨safe,eq⟩ := ok.2 t ht
  refine ⟨t.calls,safe,t.facts,?_⟩
  intro f
  rw [matching eq,sum_append]

theorem guarded_equivalence [DecidableEq N] [DecidableEq A]
    (G : Grammar N A) (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (hs : Unique G s) (ht : Unique G t)
    (plans : List (Plan (N ⊕ A)))
    (ok : checkGuard (equations G abc ns) [embed s,embed t] plans = true) :
    ∀ w, Language G s w ↔ Language G t w := by
  obtain ⟨guarded,mem⟩ := checked_guard _ _ _ ok
  exact (equivalence G abc nd all ns full s t hs ht).mpr (guarded.deep _ mem)

end Adic
end Branch
#print axioms Branch.Adic.guarded_equivalence
