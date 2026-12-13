import Guard

/-! Convert any verified derivative certificate into a two-sided guarded
certificate for the same query. No checking of terminal coefficients is
required by this conversion beyond what the derivative checker did. -/
namespace Branch.Adic
variable {N A : Type}

def liftRows (ps : List (Poly N)) : List (Poly (N ⊕ A)) := ps.map (List.map embed)

def liftUse (a : A) (t : Use N) : Use (N ⊕ A) :=
  ⟨Sum.inr a :: embed t.before,t.index,embed t.after⟩

theorem lift_sum (ps : List (Poly N)) (a : A) (u : List (Use N)) (f : List (N ⊕ A) → Bool) :
    sum (combine (liftRows ps) (u.map (liftUse a))) f =
      sum (combine ps u) (fun s => f (.inr a :: embed s)) := by
  simp only [combine,sum_bind,sum_map]
  apply sum_congr
  intro t _
  simp only [liftRows,liftUse,List.getElem?_map]
  cases e : ps[t.index]? <;> simp [inside,sum_map,embed,sum]

theorem lift_deriv [DecidableEq A] (G : Grammar N A) (p : Poly N) (a : A)
    (f : List (N ⊕ A) → Bool) :
    sum (deriv (extend G) a (p.map embed)) f =
      sum (deriv G a p) (fun s => f (embed s)) := by
  simp only [deriv,sum_bind,sum_map]
  apply sum_congr
  intro s _
  cases s with
  | nil => rfl
  | cons i s =>
    change sum (step (extend G) a (.inl i :: embed s)) f = _
    simp [step,extend,sum_map,embed]

def HasGuard (rs : List (Poly N)) (p : Poly N) :=
  ∃ ps : List (Poly N), ps.head? = some p ∧ Guarded rs ps

theorem lift_guarded [DecidableEq N] [DecidableEq A] (G : Grammar N A)
    (abc : List A) (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (c : Certificate N A) (ok : check G abc s t c = true) :
    (liftRows (A := A) c.rows).head? = some [embed s,embed t] ∧
    Guarded (equations G abc ns) (liftRows c.rows) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',
    List.mem_range] at ok
  refine ⟨?_,?_⟩
  · simp [liftRows,List.head?_map,ok.1.1]
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
  let uses := fun a => (c.plan i a).map (liftUse a)
  refine ⟨abc.flatMap uses,?_,?_⟩
  · intro v hv
    obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    rfl
  have h0 : nullable (p.map (embed (A := A))) = false := by
    rw [nullable,sum_map]
    exact (sum_congr p _ List.isEmpty (by intro t _;cases t <;> rfl)).trans (ok.1.2 p hp)
  apply (unfold_mod (extend G) Sum.inr abc _ (cover ns abc full all) _ h0).trans
  apply Modulo.formal
  intro f
  have split : sum (combine (liftRows c.rows) (abc.flatMap uses)) f =
      sum abc (fun a => sum (combine (liftRows c.rows) (uses a)) f) := by
    simp only [combine,sum_bind]
  rw [split,expand,sum_bind]
  apply sum_congr
  intro a ha
  have eq := ok.2 i hi a ha
  rw [List.getElem?_eq_getElem hi,he,Option.getD_some] at eq
  unfold uses
  rw [sum_map,lift_deriv,lift_sum,matching eq]

theorem from_derivatives [DecidableEq N] [DecidableEq A] (G : Grammar N A)
    (abc : List A) (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ i, i ∈ ns)
    (s t : List N) (c : Certificate N A) (ok : check G abc s t c = true) :
    HasGuard (equations G abc ns) [embed s,embed t] :=
  ⟨_,lift_guarded G abc all ns full s t c ok⟩

theorem guard_iff_check [DecidableEq N] (rs : List (Poly N)) (p : Poly N) :
    HasGuard rs p ↔ ∃ plans, checkGuard rs p plans = true := by
  classical
  constructor
  · rintro ⟨ps,head,h⟩
    have get (q : Poly N) : ∃ u v : List (Use N), q ∈ ps →
        u.all guard = true ∧ matchPoly q (combine ps u ++ combine rs v) = true := by
      by_cases e : q ∈ ps
      · obtain ⟨u,hu,v,hv⟩ := h q e
        refine ⟨u,v,fun _ => ⟨List.all_eq_true.mpr hu,same_match _ _ ?_⟩⟩
        intro f;rw [sum_append,hv]
      · exact ⟨[],[],fun e' => False.elim (e e')⟩
    let u := fun q => Classical.choose (get q)
    let v := fun q => Classical.choose (Classical.choose_spec (get q))
    let entry := fun q => Plan.mk q (v q) (u q)
    have names : (ps.map entry).map Plan.claim = ps := by
      simp [List.map_map,entry,Function.comp_def]
    refine ⟨ps.map entry,?_⟩
    unfold checkGuard
    simp only [names,head,beq_self_eq_true,Bool.true_and,List.all_eq_true,
      List.mem_map,Bool.and_eq_true]
    intro t ht
    obtain ⟨q,hq,rfl⟩ := ht
    have e := Classical.choose_spec (Classical.choose_spec (get q)) hq
    exact ⟨List.all_eq_true.mp e.1,e.2⟩
  · rintro ⟨plans,ok⟩
    refine ⟨plans.map Plan.claim,?_,(checked_guard _ _ _ ok).1⟩
    simp only [checkGuard,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1

end Branch.Adic
#print axioms Branch.Adic.from_derivatives
#print axioms Branch.Adic.guard_iff_check
