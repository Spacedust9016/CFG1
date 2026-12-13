import GuardSearch
/-! Cancellation and multiplication for noncommuting parity series.
No condition on the grammar is used in this file. -/
namespace Branch

variable {A N I : Type}

namespace Series
def Z : Series A := fun _ => false

def Live (x : Series A) := ∃ w, x w = true

theorem dead {x : Series A} (h : ¬Live x) : x = Z := by
  funext w; exact Bool.eq_false_iff.mpr (fun e => h ⟨w,e⟩)

theorem first {x : Series A} (h : Live x) :
    ∃ u, x u = true ∧ ∀ v : List A, v.length < u.length → x v = false := by
  classical
  obtain ⟨w,e⟩ := h
  suffices aux : ∀ n, ∀ t : List A, t.length = n → x t = true →
      ∃ u, x u = true ∧ ∀ v : List A, v.length < u.length → x v = false from
    aux _ w rfl e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht et
    by_cases f : ∃ v : List A, v.length < n ∧ x v = true
    · obtain ⟨v,hv,ev⟩ := f;exact ih _ hv v rfl ev
    · exact ⟨t,et,fun v hv => Bool.eq_false_iff.mpr
        (fun a => f ⟨v,by omega,a⟩)⟩

theorem early (x y : Series A) (u : List A)
    (h : ∀ v : List A, v.length ≤ u.length → y v = false) :
    cat x y u = false := by
  induction u generalizing x with
  | nil => simp [cat,h [] (Nat.le_refl _)]
  | cons a w ih =>
    rw [cat,h _ (Nat.le_refl _),Bool.and_false,Bool.false_xor]
    exact ih _ (fun v hv => h v (by simp;omega))

theorem lead (x y : Series A) (u v : List A)
    (ex : x u = true) (ey : y v = true)
    (sx' : ∀ t : List A, t.length < u.length → x t = false)
    (sy : ∀ t : List A, t.length < v.length → y t = false) :
    cat x y (u ++ v) = true := by
  induction u generalizing x with
  | nil =>
    cases v with
    | nil => simp [cat,ex,ey]
    | cons a w =>
      simp only [List.nil_append,cat,ex,ey]
      rw [early _ y w (fun z hz => sy z (by simp;omega))];rfl
  | cons a u ih =>
    rw [List.cons_append,cat,sx' [] (by simp),Bool.false_and,Bool.false_xor]
    exact ih (dx a x) ex (fun z hz => sx' (a::z) (by simpa using hz))

theorem Live.mul {x y : Series A} (h : Live x) (k : Live y) : Live (cat x y) := by
  obtain ⟨u,e,g⟩ := first h
  obtain ⟨v,d,f⟩ := first k
  exact ⟨u++v,lead x y u v e d g f⟩

theorem diff_live {x y : Series A} (h : x ≠ y) : Live (sx x y) := by
  apply Classical.byContradiction; intro no
  have z := dead no
  apply h;funext w
  have t := congrFun z w
  unfold sx Z at t
  cases a : x w <;> cases b : y w <;> simp [a,b] at t ⊢

theorem cancelR {x y z : Series A} (k : Live z) (e : cat x z = cat y z) : x = y := by
  apply Classical.byContradiction; intro neq
  have l := diff_live neq
  obtain ⟨w,hw⟩ := l.mul k
  simp [cat_left,e,sx] at hw

theorem cancelL {x y z : Series A} (k : Live z) (e : cat z x = cat z y) : x = y := by
  apply Classical.byContradiction; intro neq
  have l := diff_live neq
  obtain ⟨w,hw⟩ := k.mul l
  simp [cat_right,e,sx] at hw

theorem liveL {x y : Series A} (h : Live (cat x y)) : Live x := by
  apply Classical.byContradiction; intro n
  obtain ⟨w,e⟩ := h
  rw [dead n] at e; unfold Z at e; rw [cat_zero] at e;contradiction

theorem liveR {x y : Series A} (h : Live (cat x y)) : Live y := by
  apply Classical.byContradiction; intro n
  obtain ⟨w,e⟩ := h
  rw [dead n] at e; unfold Z at e; rw [cat_rzero] at e;contradiction

theorem shorter {x y : Series A} {w : List A} (h : cat x y w = true) (hx : x [] = false) :
    ∃ v : List A, v.length < w.length ∧ y v = true := by
  classical
  apply Classical.byContradiction; intro n
  cases w with
  | nil => simp [cat,hx] at h
  | cons a w =>
    rw [cat,hx,Bool.false_and,Bool.false_xor,early _ y w] at h
    · contradiction
    · exact fun v hv => Bool.eq_false_iff.mpr (fun e => n ⟨v,by simp;omega,e⟩)
end Series

theorem times_assoc (p q r : Poly N) : times (times p q) r = times p (times q r) := by
  simp [times,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem stack_append (R : I → Poly N) (u v : List I) :
    stack R (u ++ v) = times (stack R u) (stack R v) := by
  induction u with
  | nil => simp [stack,times]
  | cons i u ih => rw [List.cons_append,stack,stack,ih,times_assoc]

theorem stack_one (R : I → Poly N) (i : I) : stack R [i] = R i := by
  simp [stack,times]

theorem sum_times (p q : Poly N) (f : List N → Bool) :
    sum (times p q) f = sum p (fun s => sum q (fun t => f (s ++ t))) := by
  simp [times,sum_bind,sum_map]

namespace Modulo
variable {rs : List (Poly N)} {p q : Poly N}

theorem symm (h : Modulo rs p q) : Modulo rs q p := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun f => by rw [hu,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]⟩

theorem row (h : (p ++ q) ∈ rs) : Modulo rs p q := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  refine ⟨[⟨[],i,[]⟩],?_⟩
  intro f
  simp [combine,List.getElem?_eq_getElem hi,he,inside,sum_append,Bool.xor_left_comm,
    Bool.xor_assoc,Bool.xor_comm]

theorem mulL (h : Modulo rs p q) (r : Poly N) : Modulo rs (times r p) (times r q) := by
  induction r with
  | nil => exact .refl _ _
  | cons s r ih =>
    have hs := h.surround s []
    simp [inside] at hs
    exact hs.plus ih

theorem mulR (h : Modulo rs p q) (r : Poly N) : Modulo rs (times p r) (times q r) := by
  induction r with
  | nil => apply formal; intro f; simp [sum_times,sum,sum_zero]
  | cons s r ih =>
    have hs := h.surround [] s
    have aux (u : Poly N) : Modulo rs (times u (s::r)) (inside [] u s ++ times u r) := by
      apply formal
      intro f
      simp [sum_times,sum_append,inside,sum_map,sum,sum_xor]
    exact ((aux p).trans (hs.plus ih)).trans (aux q).symm

theorem zeroDiff (h : Modulo rs p q) : Modulo rs (p ++ q) [] :=
  (h.plus (.refl _ q)).trans (.formal (fun f => by simp [sum_append,sum]))
end Modulo
end Branch
#print axioms Branch.Series.cancelR
