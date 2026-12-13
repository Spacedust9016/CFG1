import Pieces
import Delay

/-! The guarded ideal of a grammar is closed under taking arbitrary
left derivatives. In particular a live left factor can be cancelled
from a proof, without assuming compression for the remaining factor. -/
namespace Branch.Adic.Delay
variable {N A : Type} {G : Grammar N A} {W ps rs : List (Poly N)} {p q : Poly N}

theorem ideal_link (h : ∀ r ∈ W, Link rs ps r []) (e : Modulo W p []) :
    Link rs ps p [] := by
  obtain ⟨u,hu⟩ := e
  refine Link.trans (q := combine W u) (.formal ?_) ?_
  · intro f;rw [hu,sum,Bool.false_xor]
  apply Link.close;intro t _
  cases d : W[t.index]? with
  | none => exact Link.refl _ _ _
  | some r => exact (h r (List.mem_of_getElem? d)).surround t.before t.after

theorem Tail.derived (t : Tail W p) (a : A)
    (zero : ∀ r ∈ W, nullable r = false)
    (mem : ∀ r ∈ W, deriv G a r ∈ ps) :
    Link rs ps (deriv G a p) [] := by
  induction t with
  | zero => exact Link.refl _ _ _
  | term p hp r ne =>
    exact Link.trans (.formal (right_deriv G p r (zero p hp) a))
      (.call (mem _ hp) [] r (.inr ne))
  | add _ _ ih ik =>
    rw [deriv,List.flatMap_append]
    exact ih.plus ik

theorem include_deriv (G : Grammar N A) (τ : A → N) (abc : List A)
    (ns : List N) (full : ∀ i, i ∈ ns) (h : Invariant G W) (a : A)
    (sub : ∀ r ∈ W, r ∈ ps) (mem : ∀ r ∈ W, deriv G a r ∈ ps)
    (hp : p ∈ W) : Link (rows G τ abc ns) ps (deriv G a p) [] := by
  obtain ⟨c,t,k⟩ := h _ hp
  have e := k.2 a
  rw [deriv,List.flatMap_append] at e
  have base (r) (hr : r ∈ W) := replay G τ abc ns full sub (h r hr)
  exact (Link.diff (ideal_link base e)).trans
    (t.derived a (fun _ m => (h _ m).empty) mem)

section
variable [DecidableEq A] (G : Grammar N A) (abc : List A) (nd : abc.Nodup)
  (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ i, i ∈ ns)
  {u v : Poly (N ⊕ A)}
include nd all full

/-- One new derivative per invariant row suffices. In particular a
right-only guard survives differentiation by an arbitrary letter. -/
theorem derivative (a : A) (h : HasGuard (equations G abc ns) u) :
    HasGuard (equations G abc ns) (deriv (extend G) a u) := by
  obtain ⟨W,m,inv⟩ := (exact_criterion G abc nd all ns full u).mp h
  let D := deriv (extend G) a
  let ps := D u :: (W ++ W.map D)
  have sub (r) (hr : r ∈ W) : r ∈ ps :=
    List.mem_cons_of_mem _ (List.mem_append_left _ hr)
  have mem (r) (hr : r ∈ W) : D r ∈ ps :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have der := include_deriv (extend G) Sum.inr abc _ (cover ns abc full all) inv a sub mem
    (p := u) m
  refine ⟨ps,rfl,Link.done ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with e|k
  · subst r;exact der
  rcases List.mem_append.mp k with old|new
  · exact replay _ _ _ _ (cover ns abc full all) sub (inv r old)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp new
  exact include_deriv _ _ _ _ (cover ns abc full all) inv a sub mem ht
end

theorem weaken (g : Guarded rs ps) (q : Poly N) (r) (hr : r ∈ ps) :
    Link rs (q::ps) r [] := by
    obtain ⟨u,hu,d⟩ := g r hr
    refine ⟨u.map bump,?_,?_⟩
    · intro t ht;obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht;exact hu s hs
    · simpa only [bump_combine,List.nil_append] using d

theorem formal_guard (h : HasGuard rs p) (e : ∀ f, sum q f = sum p f) : HasGuard rs q := by
  obtain ⟨ps,m,g⟩ := h
  have support := weaken g q
  refine ⟨q::ps,rfl,Link.done ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with eq|k
  · subst r;exact Link.trans (.formal e) (support _ (List.mem_of_mem_head? m))
  · exact support _ k

theorem unit_step (hq : q ∈ ps) (p : Poly N) :
    Link rs ps (times p q) (if nullable p then q else []) := by
  induction p with
  | nil => exact Link.refl _ _ _
  | cons s p ih =>
    cases s with
    | nil =>
      have h : Link rs ps (times ([]::p) q) (q ++ if nullable p then q else []) := by
        simpa [times] using (Link.refl rs ps q).plus ih
      refine h.trans (.formal ?_)
      intro f
      change sum (q ++ if nullable p then q else []) f =
        sum (if true ^^ nullable p then q else []) f
      cases nullable p <;> simp [sum_append,sum]
    | cons x s =>
      have z : Link rs ps (q.map ((x::s) ++ ·)) [] := by
        simpa [inside] using Link.call (rs := rs) hq (x::s) [] (.inl (by simp))
      simpa [times,nullable,sum] using z.plus ih

theorem unit_cancel (hp : nullable p = true) (h : HasGuard rs (times p q)) :
    HasGuard rs q := by
  obtain ⟨ps,m,g⟩ := h
  have support := weaken g q
  refine ⟨q::ps,rfl,Link.done ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with eq|k
  · subst r
    have e := unit_step (rs := rs) (show q ∈ q::ps from List.mem_cons_self) p
    rw [hp,if_pos rfl] at e
    have a := support _ (List.mem_of_mem_head? m)
    refine Link.trans (Link.diff ?_) a
    exact Link.trans (.formal (by intro f;rw [sum_append,Bool.xor_comm,sum_append]))
      (Link.trans (e.plus (.refl _ _ q)) (.formal (by intro f;simp [sum_append,sum])))
  · exact support _ k

/-- The hypothesis is a proof of the product, not merely equality
of its coefficients. A single supporting word of the left factor
is enough to propagate that proof to the other factor. -/
theorem cancel_left [DecidableEq A] (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns) (u v : Poly (N ⊕ A))
    (live : Series.Live (sem (extend G) u))
    (h : HasGuard (equations G abc ns) (times u v)) :
    HasGuard (equations G abc ns) v := by
  obtain ⟨w,hit⟩ := live
  induction w generalizing u with
  | nil => exact unit_cancel hit h
  | cons a w ih =>
    cases z : nullable u with
    | true => exact unit_cancel z h
    | false =>
      apply ih (deriv (extend G) a u)
      · exact formal_guard (derivative G abc nd all ns full a h)
          (fun f => (Factor.deriv_mul _ _ _ _ f z).symm)
      · rw [sem_deriv];exact hit

end Branch.Adic.Delay
#print axioms Branch.Adic.Delay.derivative
#print axioms Branch.Adic.Delay.cancel_left
