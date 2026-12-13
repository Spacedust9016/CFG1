import Std

/-! A finite test theorem for linear systems over noncommutative Boolean
    parity series. Only Lean's standard library is required. -/
namespace Spine
abbrev Bits (I : Type) := I → Bool
abbrev S (A I : Type) := List A → Bits I
variable {A I J K : Type}

def z : Bits I := fun _ => false
def zero : S A I := fun _ => z
def add (x y : S A I) : S A I := fun w i => x w i ^^ y w i
def root (v : Bits I) : S A I
  | [] => v
  | _::_ => z
def sub (x : S A I) (a : A) : S A I := fun w => x (a :: w)

/-- A linear map of series with coefficients acting on the right.
    Empty-root inputs split independently under each initial letter. -/
structure Lin (f : S A I → S A J) : Prop where
  plus : ∀ x y, f (add x y) = add (f x) (f y)
  empty : ∀ x, x [] = z → f x [] = z
  branch : ∀ x, x [] = z → ∀ a, sub (f x) a = f (sub x a)

theorem Lin.zmap {f : S A I → S A J} (h : Lin f) : f zero = zero := by
  have e : add (zero : S A I) zero = zero := rfl
  have g := h.plus zero zero
  rw [e] at g
  exact g.trans (by funext w i; simp [add, zero, z])

theorem Lin.comp {f : S A I → S A J} {g : S A J → S A K}
    (hg : Lin g) (hf : Lin f) : Lin (fun x => g (f x)) where
  plus x y := by rw [hf.plus, hg.plus]
  empty x e := hg.empty _ (hf.empty x e)
  branch x e a := by rw [hg.branch _ (hf.empty x e), hf.branch _ e]

def eraseRoot (x : S A I) : S A I
  | [] => z
  | a::w => x (a::w)

theorem split (x : S A I) : x = add (root (x [])) (eraseRoot x) := by
  funext w i
  cases w <;> simp [add, root, eraseRoot, z]

theorem Lin.head {f : S A I → S A J} (h : Lin f) (x : S A I) :
    f x [] = f (root (x [])) [] := by
  conv => lhs; rw [split x, h.plus]
  funext j
  simp [add, h.empty (eraseRoot x) rfl, z]

theorem Lin.recEq {f : S A I → S A J} (h : Lin f) (x : S A I)
    (a : A) (w : List A) (j : J) :
    f x (a::w) j = (f (root (x [])) (a::w) j ^^ f (sub x a) w j) := by
  have g := congrFun (congrFun (h.branch (eraseRoot x) rfl a) w) j
  change f (eraseRoot x) (a :: w) j = f (sub x a) w j at g
  conv => lhs; rw [split x, h.plus]
  exact congrArg (fun b => f (root (x [])) (a::w) j ^^ b) g

/-- If every output has zero constant term, removing a final letter
    preserves linearity. This replaces division in a larger skew field. -/
def strip (f : S A I → S A J) (b : A) (x : S A I) : S A J :=
  fun w => f x (w ++ [b])

theorem Lin.stripLin {f : S A I → S A J} (h : Lin f)
    (e : ∀ x, f x [] = z) (b : A) : Lin (strip f b) where
  plus x y := by funext w j; simp [strip, h.plus, add]
  empty x hx := (congrFun (h.branch x hx b) []).trans (e _)
  branch x hx a := by
    funext w
    exact congrFun (h.branch x hx a) (w ++ [b])

theorem normalize {f : S A I → S A J} (h : Lin f)
    (w : List A) (x : S A I) (j : J) (hw : f x w j = true) :
    ∃ p : S A I → S A J, Lin p ∧ (∀ y, f y = zero → p y = zero) ∧
      ∃ v k, p (root v) [] k = true := by
  classical
  suffices ∀ u : List A, ∀ g : S A I → S A J, Lin g → g x u.reverse j = true →
      ∃ p : S A I → S A J, Lin p ∧ (∀ y, g y = zero → p y = zero) ∧
        ∃ v k, p (root v) [] k = true from this w.reverse f h (by simpa)
  clear hw h f w
  intro u
  induction u with
  | nil =>
    intro f h hw
    exact ⟨f,h,fun _ e => e,x [],j,by rw [← h.head x]; exact hw⟩
  | cons b u ih =>
    intro f h hw
    rw [List.reverse_cons] at hw
    by_cases e : ∀ y, f y [] = z
    · obtain ⟨p,hp,hz,hv⟩ := ih _ (h.stripLin e b) hw
      exact ⟨p,hp,fun y hy => hz y (by funext l; simp [strip,hy,zero]),hv⟩
    · simp only [funext_iff, z] at e
      simp only [Classical.not_forall, Bool.not_eq_false] at e
      obtain ⟨y,k,hk⟩ := e
      exact ⟨f,h,fun _ he => he,y [],k,by rw [← h.head y]; exact hk⟩

variable {n : Nat}
def bit (i : Fin n) : Bits (Fin n) := fun j => decide (i = j)

theorem getPivot {f : S A (Fin n) → S A J} (h : Lin f)
    (v : Bits (Fin n)) (j : J) (hv : f (root v) [] j = true) :
    ∃ i, f (root (bit i)) [] j = true := by
  classical
  apply Classical.byContradiction
  intro no
  have eq : ∀ i, f (root (bit i)) [] j = false := by
    intro i
    exact Bool.eq_false_iff.mpr (fun e => no ⟨i,e⟩)
  have aux (l : List (Fin n)) (u : Bits (Fin n)) (hu : ∀ i, u i = true → i ∈ l) :
      f (root u) [] j = false := by
    induction l generalizing u with
    | nil =>
      have ez : (root u : S A (Fin n)) = zero := by
        funext w i
        cases w with
        | nil => exact Bool.eq_false_iff.mpr (by intro e; simpa using hu i e)
        | cons => rfl
      rw [ez,h.zmap]; rfl
    | cons i l ih =>
      cases e : u i with
      | false =>
        apply ih u
        intro k hk
        rcases List.mem_cons.mp (hu k hk) with rfl|hm
        · simp [e] at hk
        · exact hm
      | true =>
        let t := fun k => if i = k then false else u k
        have ht := ih t (by
          intro k hk
          have hne : i ≠ k := by intro he; simp [t,he] at hk
          exact (List.mem_cons.mp (hu k (by simpa [t,hne] using hk))).resolve_left (Ne.symm hne))
        have splitU : (root u : S A (Fin n)) = add (root (bit i)) (root t) := by
          funext w k
          by_cases hk : i = k
          · subst k; cases w <;> simp [root,add,bit,t,e,z]
          · cases w <;> simp [root,add,bit,t,hk,z]
        rw [splitU,h.plus]; simp [add,eq,ht]
  have hn := aux (List.ofFn (fun i : Fin n => i)) v (by intro i _; exact List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp [hv] at hn

/- One-coordinate elimination. Move the pivot to slot zero. -/
def swap (p i : Fin (n+1)) : Fin (n+1) :=
  if i = 0 then p else if i = p then 0 else i

@[simp] theorem swap_twice (p i : Fin (n+1)) : swap p (swap p i) = i := by
  by_cases e : i = 0
  · subst i; by_cases h : p = 0 <;> simp [swap,h]
  by_cases h : i = p
  · subst i; simp [swap,e]
  · simp [swap,e,h]

def reindex (r : J → I) (x : S A I) : S A J := fun w j => x w (r j)

theorem reindexLin (r : J → I) : Lin (reindex (A := A) r) where
  plus _ _ := rfl
  empty x h := by funext j; simp [reindex,h,z]
  branch _ _ _ := rfl

def drop (p : Fin (n+1)) : S A (Fin (n+1)) → S A (Fin n) :=
  reindex (fun i => swap p i.succ)

theorem dropLin (p : Fin (n+1)) : Lin (drop (A := A) p) :=
  reindexLin _

def ins (p : Fin (n+1)) (b : Bool) (v : Bits (Fin n)) : Bits (Fin (n+1)) :=
  fun i => Fin.cases (motive := fun _ => Bool) b v (swap p i)

@[simp] theorem ins_tail (p : Fin (n+1)) (b : Bool) (v : Bits (Fin n)) (i : Fin n) :
    ins p b v (swap p i.succ) = v i := by simp [ins]

theorem ins_eta (p : Fin (n+1)) (v : Bits (Fin (n+1))) :
    ins p (v p) (fun i => v (swap p i.succ)) = v := by
  funext i
  suffices ∀ k, ins p (v p) (fun i => v (swap p i.succ)) (swap p k) = v (swap p k) by
    simpa using this (swap p i)
  intro k
  cases k using Fin.cases with
  | zero => simp [ins, show swap p 0 = p by simp [swap], show swap p p = 0 by by_cases e : p = 0 <;> simp [swap,e]]
  | succ i => simp

variable (f : S A (Fin (n+1)) → S A J) (j : J) (p : Fin (n+1))

def headBit (v : Bits (Fin (n+1))) := f (root v) [] j

theorem toggle (h : Lin f) (hp : f (root (bit p)) [] j = true)
    (v : Bits (Fin n)) (b : Bool) :
    headBit f j (ins p b v) = (headBit f j (ins p false v) ^^ b) := by
  cases b with
  | false => simp
  | true =>
    have e : (root (ins p true v) : S A _) = add (root (ins p false v)) (root (bit p)) := by
      funext w i
      cases w with
      | cons => rfl
      | nil =>
        by_cases he : i = p
        · subst i
          have ep : swap p p = 0 := by by_cases h' : p = 0 <;> simp [swap,h']
          simp [root,add,ins,bit,ep]
        · have ep : swap p i ≠ 0 := by
            intro heq
            have := congrArg (swap p) heq
            simp [show swap p 0 = p by simp [swap]] at this
            exact he this
          simp only [root,add,ins,bit,decide_eq_false (Ne.symm he),Bool.xor_false]
          generalize hk : swap p i = k at *
          cases k using Fin.cases with
          | zero => contradiction
          | succ i => simp
    unfold headBit
    rw [e,h.plus]; simp [add,hp]

def chooseRoot (v : Bits (Fin n)) (b : Bool) :=
  ins p (headBit f j (ins p false v) ^^ b) v

def nextGoal (v : Bits (Fin (n+1))) (d : List A → Bool) (a : A) (w : List A) :=
  f (root v) (a :: w) j ^^ d (a :: w)

/-- Solve f(x)[j] = d, with the other coordinates fixed by y.
    One recursive call per input symbol, also when d is infinite. -/
def solve (y : S A (Fin n)) (d : List A → Bool) : S A (Fin (n+1))
  | [] => chooseRoot f j p (y []) (d [])
  | a :: w => solve (sub y a) (nextGoal f j (chooseRoot f j p (y []) (d [])) d a) w

theorem solve_drop (y : S A (Fin n)) (d : List A → Bool) :
    drop p (solve f j p y d) = y := by
  funext w i
  induction w generalizing y d with
  | nil => simp [drop,reindex,solve,chooseRoot]
  | cons a w ih =>
    change solve _ _ _ _ _ _ _ = _
    rw [solve]
    exact ih (sub y a) _

theorem solve_output (h : Lin f) (hp : f (root (bit p)) [] j = true)
    (y : S A (Fin n)) (d : List A → Bool) (w : List A) :
    f (solve f j p y d) w j = d w := by
  induction w generalizing y d with
  | nil =>
    rw [h.head,solve]
    unfold chooseRoot
    exact (toggle f j p h hp (y []) _).trans (by simp [← Bool.xor_assoc])
  | cons a w ih =>
    rw [h.recEq, solve]
    have he : sub (solve f j p y d) a =
        solve f j p (sub y a) (nextGoal f j (chooseRoot f j p (y []) (d [])) d a) := by
      funext r; simp [sub, solve]
    rw [he,ih]
    simp [nextGoal,← Bool.xor_assoc]

theorem solve_unique (h : Lin f) (hp : f (root (bit p)) [] j = true)
    (x : S A (Fin (n+1))) (y : S A (Fin n)) (d : List A → Bool)
    (e : drop p x = y) (ed : ∀ w, f x w j = d w) :
    x = solve f j p y d := by
  have ex (x : S A (Fin (n+1))) (d : List A → Bool) (ed : ∀ w, f x w j = d w) :
      chooseRoot f j p (drop p x []) (d []) = x [] := by
      have h0 := ed []
      rw [h.head] at h0
      have ht := toggle f j p h hp (drop p x []) (x [] p)
      have hi : ins p (x [] p) (drop p x []) = x [] := ins_eta p (x [])
      rw [hi] at ht
      change headBit f j (x []) = d [] at h0
      unfold chooseRoot
      rw [← h0,ht,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,hi]
  funext w
  induction w generalizing x y d with
  | nil => subst y; rw [solve,ex x d ed]
  | cons a u ih =>
      subst y
      rw [solve,ex x d ed]
      apply ih (sub x a) _ _ rfl
      · intro l
        have he := ed (a :: l)
        rw [h.recEq] at he
        simp [nextGoal,← he,← Bool.xor_assoc]

def liftK (y : S A (Fin n)) := solve f j p y (fun _ => false)

theorem liftLin (h : Lin f) (hp : f (root (bit p)) [] j = true) :
    Lin (liftK f j p) where
  plus x y := by
    symm
    apply solve_unique f j p h hp
    · rw [(dropLin p).plus]; unfold liftK; rw [solve_drop,solve_drop]
    · intro w
      rw [h.plus]
      simp [add,liftK,solve_output f j p h hp]
  empty x e := by
    unfold liftK
    rw [solve,e]
    have hz : ins p false z = z := ins_eta p z
    have rz : (root (z : Bits (Fin (n+1))) : S A _) = zero := by
      funext w; cases w <;> rfl
    simp [chooseRoot,headBit,hz,rz,h.zmap,zero]
    exact hz
  branch x e a := by
    have hx : liftK f j p x [] = z := by
      unfold liftK
      rw [solve,e]
      have hz : ins p false z = z := ins_eta p z
      have rz : (root (z : Bits (Fin (n+1))) : S A _) = zero := by
        funext w; cases w <;> rfl
      simp [chooseRoot,headBit,hz,rz,h.zmap,zero]
      exact hz
    apply solve_unique f j p h hp
    · rw [← (dropLin p).branch _ hx]; unfold liftK; rw [solve_drop]
    · intro w
      rw [← h.branch _ hx]
      exact solve_output f j p h hp x _ (a :: w)

theorem eliminate {g : S A (Fin (n+1)) → S A J} (hg : Lin g)
    (nonz : ¬ ∀ x, g x = zero) :
    ∃ (pr : S A (Fin (n+1)) → S A (Fin n)) (s : S A (Fin n) → S A (Fin (n+1))),
      Lin pr ∧ Lin s ∧ ∀ x, g x = zero → s (pr x) = x := by
  simp only [funext_iff,zero,z,Classical.not_forall,Bool.not_eq_false] at nonz
  obtain ⟨x,w,k,hw⟩ := nonz
  obtain ⟨q,hq,hker,v,j,hv⟩ := normalize hg w x k hw
  obtain ⟨p,hp⟩ := getPivot hq v j hv
  refine ⟨drop p,liftK q j p,dropLin p,liftLin q j p hq hp,?_⟩
  intro y hy
  symm
  apply solve_unique q j p hq hp _ _ _ rfl
  intro u
  rw [hker _ hy]; rfl

variable {B X : Type}
def run (T : B → X → X) (v : X) : List B → X
  | [] => v
  | b :: w => T b (run T v w)

/-- If a system of n states has a nonzero observation, one occurs on
    a control word of length strictly less than n. Output words are
    unrestricted. No commutation of their letters is assumed. -/
theorem cutoff (T : B → S A (Fin n) → S A (Fin n)) (v : S A (Fin n))
    (g : S A (Fin n) → S A J) (hT : ∀ b, Lin (T b)) (hg : Lin g)
    (small : ∀ w, w.length < n → g (run T v w) = zero) :
    ∀ w, g (run T v w) = zero := by
  classical
  induction n with
  | zero =>
    intro w
    have e : run T v w = zero := by funext u i; exact Fin.elim0 i
    rw [e,hg.zmap]
  | succ n ih =>
    by_cases trivial : ∀ x, g x = zero
    · exact fun w => trivial _
    obtain ⟨pr,s,hpr,hs,he⟩ := eliminate hg trivial
    let U := fun b x => pr (T b (s x))
    have hU : ∀ b, Lin (U b) := fun b => hpr.comp ((hT b).comp hs)
    have step (w : List B) (e : s (run U (pr v) w) = run T v w) (b : B) :
        run U (pr v) (b::w) = pr (run T v (b::w)) := by
      simp only [run,U,e]
    have short (w : List B) (hw : w.length < n+1) :
        s (run U (pr v) w) = run T v w := by
      induction w with
      | nil => exact he v (small [] hw)
      | cons b w h =>
        rw [step w (h (by simp at hw; omega)) b]
        exact he _ (small _ hw)
    have obs (b : B) (w : List B) : g (T b (s (run U (pr v) w))) = zero := by
      apply ih U (pr v) (fun x => g (T b (s x))) hU (hg.comp ((hT b).comp hs)) _ w
      intro u hu
      change g (T b (s (run U (pr v) u))) = zero
      rw [short u (by omega)]
      exact small (b::u) (by simp; omega)
    have full (w : List B) : s (run U (pr v) w) = run T v w := by
      induction w with
      | nil => exact short [] (by simp)
      | cons b w h =>
        rw [step w h b]
        apply he
        rw [run,← h]
        exact obs b w
    intro w
    cases w with
    | nil => exact small [] (by simp)
    | cons b w => rw [run,← full w]; exact obs b w
end Spine

#print axioms Spine.cutoff
