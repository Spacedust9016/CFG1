import Cutoff

/-! Elimination for unmarked series equations.
    A variable is a whole formal series. Its branch on each initial
    letter is an affine combination of the variables with right weights.
    All conditions use actual series equality, over GF(2). -/
namespace Spine
variable {A I J K : Type} {n : Nat}

/-- An affine combination with an arbitrary constant series. -/
structure Aff (A I J : Type) where
  op : S A I → S A J
  lin : Lin op
  bias : S A J

def Aff.eval (t : Aff A I J) (x : S A I) : S A J := add (t.op x) t.bias

def Aff.after (t : Aff A J K) (s : Aff A I J) : Aff A I K :=
  ⟨fun x => t.op (s.op x), t.lin.comp s.lin, t.eval s.bias⟩

theorem Aff.after_eval (t : Aff A J K) (s : Aff A I J) (x : S A I) :
    (t.after s).eval x = t.eval (s.eval x) := by
  funext w i
  simp only [after,eval,t.lin.plus,add,Bool.xor_assoc]

def Aff.linear (f : S A I → S A J) (h : Lin f) : Aff A I J := ⟨f,h,zero⟩

@[simp] theorem Aff.eval_linear (f : S A I → S A J) (h : Lin f) (x : S A I) :
    (Aff.linear f h).eval x = f x := by funext w j; simp [linear,eval,add,zero,z]

theorem Aff.atRoot (t : Aff A I J) (x : S A I) :
    t.eval x [] = t.eval (root (x [])) [] := by
  funext j
  simp only [eval,add]
  rw [t.lin.head x]

/-- A guarded system is specified by the coefficients of ε and left derivatives. -/
structure Sys (A I : Type) where
  initial : Bits I
  step : A → Aff A I I

def Sys.Sol (d : Sys A I) (x : S A I) :=
  x [] = d.initial ∧ ∀ a, sub x a = (d.step a).eval x

def Agree (x y : S A I) (m : Nat) := ∀ w : List A, w.length < m → x w = y w

theorem Lin.causal {f : S A I → S A J} (h : Lin f) {x y : S A I} {m : Nat}
    (e : Agree x y m) : Agree (f x) (f y) m := by
  intro w
  induction w generalizing x y m with
  | nil =>
    intro h0
    rw [h.head x, h.head y, e [] h0]
  | cons a w ih =>
    intro h0
    have ec : Agree (sub x a) (sub y a) (m-1) := by
      intro v hv
      exact e (a :: v) (by simp; omega)
    have e0 := e [] (by simp at *; omega)
    have ew := ih ec (by simp at *; omega)
    funext j
    rw [h.recEq x, h.recEq y,e0,ew]

theorem Aff.causal (t : Aff A I J) {x y : S A I} {m : Nat} (e : Agree x y m) :
    Agree (t.eval x) (t.eval y) m := by
  intro w hw
  funext j
  simp only [eval,add,t.lin.causal e w hw]

def Sys.iter (d : Sys A I) : Nat → S A I
  | 0 => zero
  | m+1 => fun u => match u with
    | [] => d.initial
    | a::w => (d.step a).eval (d.iter m) w

theorem Sys.stable (d : Sys A I) (m l : Nat) (hle : m ≤ l) :
    Agree (d.iter m) (d.iter l) m := by
  induction m generalizing l with
  | zero => intro u h; omega
  | succ m ih =>
    cases l with
    | zero => omega
    | succ l =>
      intro u hu
      cases u with
      | nil => rfl
      | cons a w =>
        exact (d.step a).causal (ih l (by omega)) w (by simpa using hu)

def Sys.value (d : Sys A I) : S A I := fun w => d.iter (w.length+1) w

theorem Sys.solution (d : Sys A I) : d.Sol d.value := by
  refine ⟨rfl,?_⟩
  intro a
  funext w
  have e : Agree (d.iter (w.length+1)) d.value (w.length+1) := by
    intro u hu
    exact (d.stable (u.length+1) (w.length+1) (by omega) u (by omega)).symm
  exact (d.step a).causal e w (by omega)

theorem Sys.unique (d : Sys A I) {x y : S A I} (hx : d.Sol x) (hy : d.Sol y) :
    x = y := by
  have e : ∀ m, Agree x y m := by
    intro m
    induction m with
    | zero => intro w hw; omega
    | succ m ih =>
      intro w hw
      cases w with
      | nil => exact hx.1.trans hy.1.symm
      | cons a w =>
        change sub x a w = sub y a w
        rw [hx.2,hy.2]
        exact (d.step a).causal ih w (by simpa using hw)
  funext w
  exact e (w.length+1) w (by omega)

/-- A test asks whether a row applied to the unknown equals a target series. -/
structure Test (A I : Type) where
  rowFn : S A I → S A Unit
  lin : Lin rowFn
  target : S A Unit

def Test.Holds (t : Test A I) (x : S A I) := t.rowFn x = t.target

def Test.pull (t : Test A J) (s : Aff A I J) : Test A I :=
  ⟨fun y => t.rowFn (s.op y), t.lin.comp s.lin, add t.target (t.rowFn s.bias)⟩

theorem Test.pull_iff (t : Test A J) (s : Aff A I J) (y : S A I) :
    (t.pull s).Holds y ↔ t.Holds (s.eval y) := by
  simp only [Holds,pull,Aff.eval,t.lin.plus,funext_iff,add]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro i
  cases t.rowFn (s.op y) w i <;> cases t.target w i <;> cases t.rowFn s.bias w i <;> decide

def Test.peel (t : Test A I) (a : A) (hz : ∀ x, t.rowFn x [] = z) : Test A I :=
  ⟨strip t.rowFn a,t.lin.stripLin hz a,fun w => t.target (w ++ [a])⟩

theorem Test.peel_nec (t : Test A I) (a : A) (hz : ∀ x, t.rowFn x [] = z)
    (x : S A I) (e : t.Holds x) : (t.peel a hz).Holds x := by
  funext w; exact congrFun e (w ++ [a])

/-- A nonzero observation yields an auxiliary necessary condition with a
    unit pivot. The original observation is retained to check sufficiency. -/
theorem Test.pivot (t : Test A (Fin n)) (nonz : ¬ ∀ x, t.rowFn x = zero) :
    ∃ (q : Test A (Fin n)) (p : Fin n),
      q.rowFn (root (bit p)) [] () = true ∧ ∀ x, t.Holds x → q.Holds x := by
  classical
  simp only [funext_iff,zero,z,Classical.not_forall,Bool.not_eq_false] at nonz
  obtain ⟨x,w,k,hw⟩ := nonz
  suffices ∀ u : List A, ∀ r : Test A (Fin n), r.rowFn x u.reverse k = true →
      ∃ (q : Test A (Fin n)) (p : Fin n),
        q.rowFn (root (bit p)) [] () = true ∧ ∀ y, r.Holds y → q.Holds y from
    this w.reverse t (by simpa)
  intro u
  induction u with
  | nil =>
    intro r hr
    have h := r.lin.head x
    obtain ⟨p,hp⟩ := getPivot r.lin (x []) k (by rw [← h]; exact hr)
    exact ⟨r,p,hp,fun _ e => e⟩
  | cons a u ih =>
    intro r hr
    by_cases h : ∀ y, r.rowFn y [] = z
    · rw [List.reverse_cons] at hr
      obtain ⟨q,p,hp,hq⟩ := ih (r.peel a h) hr
      exact ⟨q,p,hp,fun y e => hq y (r.peel_nec a h y e)⟩
    · simp only [funext_iff,z,Classical.not_forall,Bool.not_eq_false] at h
      obtain ⟨y,i,hi⟩ := h
      obtain ⟨p,hp⟩ := getPivot r.lin (y []) i (by rw [← r.lin.head y]; exact hi)
      exact ⟨r,p,hp,fun _ e => e⟩


variable (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (hp : q.rowFn (root (bit p)) [] () = true)

def proj (A : Type) (p : Fin (n+1)) : Aff A (Fin (n+1)) (Fin n) :=
  Aff.linear (drop p) (dropLin p)

def sectionMap (hp : q.rowFn (root (bit p)) [] () = true) :
    Aff A (Fin n) (Fin (n+1)) :=
  ⟨liftK q.rowFn () p,liftLin q.rowFn () p q.lin hp,
    solve q.rowFn () p zero (fun w => q.target w ())⟩

include hp in
theorem section_drop (y : S A (Fin n)) :
    drop p ((sectionMap q p hp).eval y) = y := by
  simp only [sectionMap,Aff.eval,(dropLin p).plus,liftK,solve_drop]
  funext w i; simp [add,zero,z]

include hp in
theorem section_holds (y : S A (Fin n)) :
    q.Holds ((sectionMap q p hp).eval y) := by
  unfold Test.Holds
  simp only [sectionMap,Aff.eval,q.lin.plus,liftK]
  funext w i
  cases i
  simp [add,solve_output q.rowFn () p q.lin hp]

include hp in
theorem joint_inj (x y : S A (Fin (n+1))) (e : drop p x = drop p y)
    (h : q.rowFn x = q.rowFn y) : x = y := by
  have aux (u : S A (Fin (n+1))) :
      u = solve q.rowFn () p (drop p u) (fun w => q.rowFn u w ()) :=
    solve_unique q.rowFn () p q.lin hp u _ _ rfl (fun _ => rfl)
  exact (aux x).trans (by rw [e,h]; exact (aux y).symm)

variable (d : Sys A (Fin (n+1)))

def reduceSys (d : Sys A (Fin (n+1))) (p : Fin (n+1))
    (s : Aff A (Fin n) (Fin (n+1))) : Sys A (Fin n) :=
  ⟨drop (A := A) p (root d.initial) [], fun a => (proj A p).after ((d.step a).after s)⟩

/-- The coordinate that was eliminated must still obey its original
    recursion. Recover this condition one initial letter at a time. -/
def guardTest (d : Sys A I) (q : Test A I) (a : A) : Test A I :=
  ⟨fun x => q.rowFn ((d.step a).op x), q.lin.comp (d.step a).lin,
    add (add (sub q.target a) (sub (q.rowFn (root d.initial)) a))
        (q.rowFn (d.step a).bias)⟩

theorem guard_iff {I : Type} (d : Sys A I) (q : Test A I) (a : A)
    (x : S A I) (h0 : x [] = d.initial) (hq : q.Holds x) :
    (guardTest d q a).Holds x ↔
      q.rowFn (sub x a) = q.rowFn ((d.step a).eval x) := by
  have he : sub q.target a = add (sub (q.rowFn (root d.initial)) a) (q.rowFn (sub x a)) := by
    unfold Test.Holds at hq
    rw [← hq,← h0]
    funext w j; exact q.lin.recEq x a w j
  simp only [Test.Holds,guardTest,he,Aff.eval,q.lin.plus,funext_iff,add]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro i
  cases sub (q.rowFn (root d.initial)) a w i <;>
    cases q.rowFn (sub x a) w i <;>
    cases q.rowFn (d.step a).bias w i <;>
    cases q.rowFn ((d.step a).op x) w i <;> decide

/- The test set grows by one guard per letter. The state count drops by one. -/
include hp in
theorem reduction {L : Type} (tests : L → Test A (Fin (n+1)))
    (necessary : ∀ x, (∀ l, (tests l).Holds x) → q.Holds x) :
    (∀ l, (tests l).Holds d.value) ↔
      let s := sectionMap q p hp
      let e := reduceSys d p s
      s.eval (root e.initial) [] = d.initial ∧
      (∀ l, ((tests l).pull s).Holds e.value) ∧
      (∀ a, ((guardTest d q a).pull s).Holds e.value) := by
  let s := sectionMap q p hp
  let e := reduceSys d p s
  have step (a : A) (y : S A (Fin n)) :
      (e.step a).eval y = drop p ((d.step a).eval (s.eval y)) := by
    simp [e,reduceSys,Aff.after_eval,proj]
  have e0 := e.solution.1
  have d0 := d.solution.1
  constructor
  · intro all
    have hq := necessary d.value all
    have lift : s.eval (drop p d.value) = d.value := by
      apply joint_inj q p hp
      · exact section_drop q p hp _
      · exact (section_holds q p hp _).trans (Eq.symm hq)
    have small : e.Sol (drop p d.value) := by
      constructor
      · funext i
        simp [e,reduceSys,drop,reindex,d0,root]
      · intro a
        rw [step,lift,← d.solution.2 a]; rfl
    have hval : s.eval e.value = d.value := by rw [e.unique e.solution small,lift]
    refine ⟨?_,?_,?_⟩
    · change s.eval (root e.initial) [] = _
      rw [← e0,← s.atRoot e.value,hval,d0]
    · intro l
      rw [Test.pull_iff]
      exact hval.symm ▸ all l
    · intro a
      rw [Test.pull_iff]
      change (guardTest d q a).Holds (s.eval e.value)
      rw [hval,guard_iff _ _ _ _ d0 hq,d.solution.2 a]
  · rintro ⟨init,old,guards⟩
    let x := s.eval e.value
    have hx0 : x [] = d.initial := by
      unfold x; rw [s.atRoot,e0]; exact init
    have hx : d.Sol x := by
      refine ⟨hx0,?_⟩
      intro a
      apply joint_inj q p hp
      · change sub (drop p x) a = _
        have xd : drop p x = e.value := section_drop q p hp _
        rw [xd,e.solution.2 a,step]
      · apply (guard_iff d q a x hx0 (section_holds q p hp _)).mp
        exact (Test.pull_iff _ _ _).mp (guards a)
    intro l
    rw [d.unique d.solution hx]
    exact (Test.pull_iff _ _ _).mp (old l)
end Spine

#print axioms Spine.Test.pivot
#print axioms Spine.reduction
