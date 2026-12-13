import Commuting
/-! Division for binary-coefficient series in noncommuting letters.
The two-generator argument follows the idea of P. M. Cohn,
Free Ideal Rings and Localization in General Rings, Proposition 6.7.3.
All algebra used below is proved locally. -/
namespace Branch.Series
variable {A : Type}

def E : Series A := List.isEmpty

theorem one_left (x : Series A) : cat E x = x := by
  funext w
  cases w with
  | nil => simp [cat,E]
  | cons a w =>
    have z : dx a (E (A := A)) = fun _ => false := rfl
    rw [cat,z,cat_zero,Bool.xor_false];rfl

theorem one_right (x : Series A) : cat x E = x := by
  funext w
  induction w generalizing x with
  | nil => simp [cat,E]
  | cons a w ih =>
    rw [cat,ih,show E (a::w) = false from rfl,Bool.and_false,Bool.false_xor];rfl

theorem assoc (x y z : Series A) : cat (cat x y) z = cat x (cat y z) := by
  funext w
  induction w generalizing x with
  | nil => simp [cat,Bool.and_assoc]
  | cons a w ih =>
    have d : dx a (cat x y) =
        sx (if x [] then dx a y else fun _ => false) (cat (dx a x) y) := by
      funext u;rw [dx,cat];cases ex : x [] <;> simp [sx,ex,dx]
    rw [cat,d,cat_left,sx,ih];simp only [cat]
    cases ex : x [] <;> simp [cat_zero,Bool.xor_assoc]

theorem local_right (x y z : Series A) (w : List A)
    (e : ∀ v : List A, v.length ≤ w.length → y v = z v) :
    cat x y w = cat x z w := by
  induction w generalizing x with
  | nil => rw [cat,cat,e _ (Nat.le_refl _)]
  | cons a w ih =>
    rw [cat,cat,e _ (Nat.le_refl _),ih _ (fun v hv => e v (by simp;omega))]

def iterate (x y : Series A) : Nat → Series A
  | 0 => Z
  | n+1 => sx y (cat x (iterate x y n))

theorem stable (x y : Series A) (hx : x [] = false) (w : List A)
    (i j : Nat) (hi : w.length < i) (hj : w.length < j) :
    iterate x y i w = iterate x y j w := by
  suffices aux : ∀ n, ∀ w : List A, w.length = n → ∀ i j, n < i → n < j →
      iterate x y i w = iterate x y j w from aux _ w rfl i j hi hj
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v len k l hk hl
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        rw [iterate,iterate,sx,sx]
        cases v with
        | nil => simp [cat,hx]
        | cons a v =>
          simp only [cat,hx,Bool.false_and,Bool.false_xor]
          congr 1
          apply local_right
          intro t ht
          simp at len
          exact ih t.length (by omega) t rfl k l (by omega) (by omega)

theorem solve (x y : Series A) (hx : x [] = true) : ∃ z, cat x z = y := by
  let p := sx x E
  have h : p [] = false := by simp [p,sx,E,hx]
  let z := fun w : List A => iterate p y (w.length+1) w
  have key : z = sx y (cat p z) := by
    funext w
    have e : z w = iterate p y (w.length+2) w :=
      stable p y h w _ _ (Nat.lt_succ_self _) (by omega)
    rw [e,iterate,sx,sx]
    congr 1
    exact local_right _ _ _ w (fun v hv =>
      stable p y h v (w.length+1) (v.length+1) (by omega) (by omega))
  refine ⟨z,?_⟩
  funext w
  have e := congrFun key w
  simp only [p,cat_left,one_left,sx] at e
  exact (show ∀ a b c : Bool, c = (b ^^ (a ^^ c)) → a = b by decide) _ _ _ e

def FirstAt (x : Series A) (w : List A) :=
  x w = true ∧ ∀ v : List A, v.length < w.length → x v = false

theorem strip (x f : Series A) (w v : List A)
    (h : ∀ u : List A, u.length < w.length → x u = false) :
    cat x f (w++v) = cat (fun t => x (w++t)) f v := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append,cat,h [] (by simp),Bool.false_and,Bool.false_xor]
    exact ih _ (fun u lt => h (a::u) (by simpa using lt))

/-- A nonzero common right multiple forces a left factorization in the
direction determined by the shortest supporting words. -/
theorem divide {x y f g : Series A} {u v : List A}
    (hx : FirstAt x u) (hy : FirstAt y v) (ord : v.length ≤ u.length)
    (live : Live f) (e : cat x f = cat y g) : ∃ z, x = cat y z := by
  let a := fun t => x (v++t)
  let b := fun t => y (v++t)
  have lead_b : b [] = true := by simp [b,hy.1]
  obtain ⟨z,hz⟩ := solve b a lead_b
  have rel : cat a f = cat b g := by
    funext w
    exact (strip x f v w (fun t lt => hx.2 _ (by omega))).symm.trans
      ((congrFun e _).trans (strip y g v w hy.2))
  have gz : cat z f = g := by
    apply cancelL (show Live b from ⟨[],lead_b⟩)
    rw [← assoc,hz,rel]
  exact ⟨z,cancelR live (by rw [assoc,gz,e])⟩

end Branch.Series
#print axioms Branch.Series.divide
