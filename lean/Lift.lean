import Bound
/-! An executable reduction parametric in a representation of right weights.
    No finite-state hypothesis is required on the coefficients themselves. -/
namespace Spine
namespace Lift
variable {A I J : Type} {n : Nat}

inductive Answer (x : S A Unit) where
  | off (h : x = zero)
  | on (w : List A) (h : x w () = true)

/-- Codes carry data, indexed by their semantics. The only search primitive
    the caller must supply is zeroness of scalar coefficient series with a
    word when nonzero. There is no equivalence query on the unknown vector. -/
structure Backend (A : Type) where
  Code : {I J : Type} → Aff A I J → Type
  bias : ∀ {n} (q : Test A (Fin n)), Code (asAff q) → Answer q.target
  entry : ∀ {n} (q : Test A (Fin n)), Code (asAff q) → ∀ i, Answer (q.rowFn (root (bit i)))
  peel : ∀ {n} (q : Test A (Fin n)) (a : A) (e : ∀ x, q.rowFn x [] = z),
    Code (asAff q) → Code (asAff (q.peel a e))
  sectionC : ∀ {n} (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (hp : q.rowFn (root (bit p)) [] () = true),
    Code (asAff q) → Code (sectionMap q p hp)
  pull : ∀ {I J} (q : Test A J) (s : Aff A I J),
    Code (asAff q) → Code s → Code (asAff (q.pull s))
  guard : ∀ {I} (d : Sys A I) (q : Test A I) (a : A),
    Code (asAff q) → Code (d.step a) → Code (asAff (guardTest d q a))
  reduce : ∀ {n} (d : Sys A (Fin (n+1))) (p : Fin (n+1))
    (s : Aff A (Fin n) (Fin (n+1))) (a : A),
    Code (d.step a) → Code s → Code ((reduceSys d p s).step a)

inductive Lookup {I : Type} (P : I → Prop) (l : List I) where
  | found (i : I) (h : P i)
  | absent (h : ∀ i ∈ l, ¬P i)

def lookup (P : I → Prop) [DecidablePred P] : (l : List I) → Lookup P l
  | [] => .absent (by simp)
  | i::l =>
    if e : P i then .found i e
    else match lookup P l with
    | .found j hj => .found j hj
    | .absent h => .absent (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hm
        · exact e
        · exact h k hm)

def coords (n : Nat) := List.ofFn (fun i : Fin n => i)
theorem present (i : Fin n) : i ∈ coords n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem emptyHead (q : Test A (Fin n))
    (h : ∀ i ∈ coords n, ¬q.rowFn (root (bit i)) [] () = true) :
    ∀ x, q.rowFn x [] = z := by
  intro x; funext j
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,hi⟩ := getPivot q.lin (x []) j (by rw [← q.lin.head x];exact e)
  exact h i (present i) hi

theorem zeroRow (q : Test A (Fin n)) (h : ∀ i, q.rowFn (root (bit i)) = zero) :
    ∀ x, q.rowFn x = zero := by
  have hv (v : Bits (Fin n)) (u : List A) : q.rowFn (root v) u () = false := by
    classical
    let f := fun (x : S A (Fin n)) (w : List A) => q.rowFn (root (x w)) u
    have lf : Lin f := by
      have rz : (root z : S A (Fin n)) = zero := by funext w;cases w <;> rfl
      constructor
      · intro x y
        funext w i
        have e : (root (add x y w) : S A _) = add (root (x w)) (root (y w)) := by
          funext l j; cases l <;> rfl
        simp only [f,e,q.lin.plus]; rfl
      · intro x hx; simp [f,hx,rz,q.lin.zmap,root,zero]
      · intro x hx a; rfl
    apply Bool.eq_false_iff.mpr;intro e
    obtain ⟨i,hi⟩ := getPivot lf v () e
    change q.rowFn (root (bit i)) u () = true at hi
    rw [h] at hi;contradiction
  intro x
  funext w j
  induction w generalizing x with
  | nil => rw [q.lin.head];exact hv _ _
  | cons a w ih => rw [q.lin.recEq,hv,ih];rfl

variable (b : Backend A)

inductive Found (q : Test A (Fin n)) (l : List (Fin n)) where
  | yes (i : Fin n) (w : List A) (e : q.rowFn (root (bit i)) w () = true)
  | no (e : ∀ i ∈ l, q.rowFn (root (bit i)) = zero)

def findEntry (q : Test A (Fin n)) (c : b.Code (asAff q)) :
    (l : List (Fin n)) → Found q l
  | [] => .no (by simp)
  | i::l =>
    match b.entry q c i with
    | .on w h => .yes i w h
    | .off e =>
      match findEntry q c l with
      | .yes j w h => .yes j w h
      | .no h => .no (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|hm
          · exact e
          · exact h j hm)

structure Pivot (necessaryFor : S A (Fin n) → Prop) where
  q : Test A (Fin n)
  code : b.Code (asAff q)
  p : Fin n
  unit : q.rowFn (root (bit p)) [] () = true
  needed : ∀ x, necessaryFor x → q.Holds x

def makePivot (t : Test A (Fin n)) (ct : b.Code (asAff t)) (i : Fin n)
    (u : List A) (hw : t.rowFn (root (bit i)) u.reverse () = true) :
    Pivot b t.Holds :=
  match u with
  | [] => ⟨t,ct,i,hw,fun _ e => e⟩
  | a::w =>
    match lookup (fun p => t.rowFn (root (bit p)) [] () = true) (coords n) with
    | .found p e => ⟨t,ct,p,e,fun _ h => h⟩
    | .absent h =>
      let hz := emptyHead t h
      let r := makePivot (t.peel a hz) (b.peel t a hz ct) i w
        (by rw [List.reverse_cons] at hw;exact hw)
      ⟨r.q,r.code,r.p,r.unit,fun x he => r.needed x (t.peel_nec a hz x he)⟩
termination_by structural u

inductive Batch {L : Type} (t : L → Test A (Fin n)) (l : List L) where
  | next (p : Pivot b (fun x => ∀ i, (t i).Holds x))
  | bad (e : ∀ x, ¬∀ i, (t i).Holds x)
  | good (e : ∀ x, ∀ i ∈ l, (t i).Holds x)

def search {L : Type} (t : L → Test A (Fin n)) (ct : ∀ i, b.Code (asAff (t i))) :
    (l : List L) → Batch b t l
  | [] => .good (by simp)
  | i::l =>
    match findEntry b (t i) (ct i) (coords n) with
    | .yes j w h =>
      let p := makePivot b (t i) (ct i) j w.reverse (by simpa)
      .next ⟨p.q,p.code,p.p,p.unit,fun x all => p.needed x (all i)⟩
    | .no h =>
      have ho := zeroRow (t i) (fun j => h j (present j))
      match b.bias (t i) (ct i) with
      | .on w h => .bad (by
          intro x all
          have e : (t i).target = zero := (all i).symm.trans (ho x)
          rw [e] at h; contradiction)
      | .off e =>
        match search t ct l with
        | .next p => .next p
        | .bad he => .bad he
        | .good ok => .good (by
            intro x j hj
            rcases List.mem_cons.mp hj with rfl|hm
            · exact (ho x).trans e.symm
            · exact ok x j hm)

def sameRoot (x y : Bits (Fin n)) : Decidable (x = y) :=
  match lookup (fun i => x i ≠ y i) (coords n) with
  | .found i e => isFalse (fun h => e (congrFun h i))
  | .absent h => isTrue (funext fun i => Decidable.not_not.mp (h i (present i)))

def runTests (abc : List A) (full : ∀ a, a ∈ abc)
    (n : Nat) (d : Sys A (Fin n)) (cd : ∀ a, b.Code (d.step a))
    (L : Type) (l : List L) (total : ∀ i, i ∈ l)
    (t : L → Test A (Fin n)) (ct : ∀ i, b.Code (asAff (t i))) :
    Decidable (∀ i, (t i).Holds d.value) :=
  match search b t ct l with
  | .good h => isTrue (fun i => h d.value i (total i))
  | .bad h => isFalse (h d.value)
  | .next piv =>
    match n with
    | 0 => Fin.elim0 piv.p
    | k+1 =>
      let q := piv.q
      let p := piv.p
      let s := sectionMap q p piv.unit
      let cs := b.sectionC q p piv.unit piv.code
      let e := reduceSys d p s
      let ce := fun a => b.reduce d p s a (cd a) cs
      have eq := reduction q p piv.unit d t piv.needed
      match sameRoot (s.eval (root e.initial) []) d.initial with
      | isFalse h => isFalse (fun all => h (eq.mp all).1)
      | isTrue h =>
        let more : Sum L A → Test A (Fin k) := Sum.elim
          (fun i => (t i).pull s) (fun a => (guardTest d q a).pull s)
        let cm : ∀ j, b.Code (asAff (more j)) := fun j => match j with
          | .inl i => b.pull (t i) s (ct i) cs
          | .inr a => b.pull (guardTest d q a) s (b.guard d q a piv.code (cd a)) cs
        let inputs : List (Sum L A) := l.map Sum.inl ++ abc.map Sum.inr
        have covering : ∀ j, j ∈ inputs := by
          intro j;cases j <;> simp [inputs,List.mem_map,full,total]
        match runTests abc full k e ce _ inputs covering more cm with
        | isTrue yes => isTrue (eq.mpr ⟨h,fun i => yes (.inl i),fun a => yes (.inr a)⟩)
        | isFalse no => isFalse (by
            intro all
            obtain ⟨_,old,guard⟩ := eq.mp all
            apply no; intro j;cases j with
            | inl i => exact old i
            | inr a => exact guard a)
termination_by structural n
end Lift
end Spine
#print axioms Spine.Lift.runTests
