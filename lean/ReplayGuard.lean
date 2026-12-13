import Three

/-! A calculus for one simultaneous guarded step. All conclusions are
formal polynomial identities, including the substitution of a fact
whose own derivation already guards every recursive call. -/
namespace Branch.Adic
variable {N A I : Type} {rs ps : List (Poly N)} {p q r s : Poly N}

def Link (rs ps : List (Poly N)) (p q : Poly N) :=
  ∃ u : List (Use N), (∀ t ∈ u, guard t = true) ∧ Modulo rs p (q ++ combine ps u)

namespace Link

theorem ofMod (h : Modulo rs p q) : Link rs ps p q :=
  ⟨[],by simp,by simpa [combine] using h⟩

theorem formal (e : ∀ f, sum p f = sum q f) : Link rs ps p q := ofMod (.formal e)
theorem refl (rs ps : List (Poly N)) (p : Poly N) : Link rs ps p p := ofMod (.refl _ _)

theorem plus (h : Link rs ps p q) (k : Link rs ps r s) :
    Link rs ps (p++r) (q++s) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := k
  refine ⟨u++v,fun t ht => (List.mem_append.mp ht).elim (hu t) (hv t),
    (eu.plus ev).trans (.formal ?_)⟩
  intro f
  simp [combine,List.flatMap_append,sum_append,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem trans (h : Link rs ps p q) (k : Link rs ps q r) : Link rs ps p r := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := k
  refine ⟨v++u,fun t ht => (List.mem_append.mp ht).elim (hv t) (hu t),?_⟩
  simpa [combine,List.flatMap_append] using eu.trans (ev.plus (.refl _ (combine ps u)))

theorem diff (h : Link rs ps (p++q) []) : Link rs ps p q :=
  (formal (by intro f; simp [sum_append,sum]) : Link rs ps p ((p++q)++q)).trans
    (h.plus (.refl _ _ q))

theorem surround (h : Link rs ps p q) (l r : List N) :
    Link rs ps (inside l p r) (inside l q r) := by
  obtain ⟨u,hu,e⟩ := h
  refine ⟨u.map (fun t => ⟨l ++ t.before,t.index,t.after ++ r⟩),?_,
    (e.surround l r).trans (.formal ?_)⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have safe := hu z hz
    cases a : z.before <;> cases b : z.after <;> simp [guard,a,b] at safe ⊢
  · intro f
    simp [combine,List.flatMap_map,sum_bind,inside,sum_map,List.append_assoc,sum_append]

theorem call (hp : p ∈ ps) (l r : List N) (nonempty : l ≠ [] ∨ r ≠ []) :
    Link rs ps (inside l p r) [] := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem hp
  refine ⟨[⟨l,i,r⟩],?_,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    cases l <;> cases r <;> simp [guard] at *
  · simp only [combine,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,
      List.getElem?_eq_getElem hi,e,Option.getD_some]
    exact .refl _ _

theorem gather (xs : List I) (f g : I → Poly N)
    (h : ∀ i ∈ xs, Link rs ps (f i) (g i)) :
    Link rs ps (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .refl _ _ _
  | cons i is ih =>
    exact (h i (by simp)).plus (ih (fun j hj => h j (by simp [hj])))

theorem close (xs : List I) (f : I → Poly N)
    (h : ∀ i ∈ xs, Link rs ps (f i) []) : Link rs ps (xs.flatMap f) [] := by
  have z : xs.flatMap (fun _ => ([] : Poly N)) = [] := by induction xs <;> simp_all
  simpa only [z] using gather xs f (fun _ => []) h

theorem done (h : ∀ p ∈ ps, Link rs ps p []) : Guarded rs ps := h

end Link

/-- Enough to keep the original claims inside the grammar. The
auxiliary letter symbols are only used in the proof of a row. -/
def LiftLink (rs : List (Poly (N ⊕ A))) (ps : List (Poly N)) (p q : Poly N) :=
  Link rs (liftRows ps) (p.map embed) (q.map embed)

variable {es : List (Poly (N ⊕ A))}

theorem LiftLink.trans (h : LiftLink es ps p q) (k : LiftLink es ps q r) :
    LiftLink es ps p r := Link.trans h k

theorem LiftLink.formal (e : ∀ f, sum p f = sum q f) : LiftLink es ps p q := by
  apply Link.formal
  intro f;rw [sum_map,sum_map,e]

theorem LiftLink.right (h : LiftLink es ps p q) (r : List N) :
    LiftLink es ps (inside [] p r) (inside [] q r) := by
  unfold LiftLink at *
  simpa [embed,inside,List.map_map,Function.comp_def] using h.surround [] (embed r)

theorem LiftLink.gather (xs : List I) (f g : I → Poly N)
    (h : ∀ i ∈ xs, LiftLink es ps (f i) (g i)) :
    LiftLink es ps (xs.flatMap f) (xs.flatMap g) := by
  unfold LiftLink;rw [List.map_flatMap,List.map_flatMap]
  exact Link.gather xs _ _ h

theorem LiftLink.close (xs : List I) (f : I → Poly N)
    (h : ∀ i ∈ xs, LiftLink es ps (f i) []) : LiftLink es ps (xs.flatMap f) [] := by
  have z : xs.flatMap (fun _ => ([] : Poly N)) = [] := by induction xs <;> simp_all
  simpa only [z] using gather xs f (fun _ => []) h

theorem LiftLink.call (hp : p ∈ ps) (l : List N) (hl : l ≠ []) :
    LiftLink es ps (inside l p []) [] := by
  have k : p.map (embed (A := A)) ∈ liftRows ps := List.mem_map.mpr ⟨p,hp,rfl⟩
  unfold LiftLink
  simpa [inside,List.map_map,Function.comp_def,embed] using
    Link.call (rs := es) k (embed l) [] (.inl (by simpa [embed] using hl))

end Branch.Adic
