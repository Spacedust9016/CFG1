import Nested

namespace Nested.Algebra
variable {A Q R : Type}
variable (g : Algebra A Q) (h : Algebra A R)

/-- A shared matching discipline makes the two stacks advance together. -/
def pair : Algebra A (Q × R) where
  one := (g.one,h.one)
  mul x y := (g.mul x.1 y.1, h.mul x.2 y.2)
  assoc := by intros;simp [g.assoc,h.assoc]
  lid := by intros;simp [g.lid,h.lid]
  rid := by intros;simp [g.rid,h.rid]
  wrap x := (g.wrap x.1,h.wrap x.2)
  left := (g.left,h.left)
  right := (g.right,h.right)
  lit a := (g.lit a,h.lit a)
  accept x := g.accept x.1 ^^ h.accept x.2

def project (p : Q → R) (x : Config Q) : Config R := (p x.1,x.2.map p)

structure Maps (p : Q → R) : Prop where
  e : p g.one = h.one
  m : ∀ x y, p (g.mul x y) = h.mul (p x) (p y)
  w : ∀ x, p (g.wrap x) = h.wrap (p x)
  c : p g.left = h.left
  r : p g.right = h.right
  t : ∀ a, p (g.lit a) = h.lit a

theorem mapEval (p : Q → R) (f : Maps g h p) (u : List (Letter A)) :
    p (g.eval u) = h.eval u := by
  have fin (x : Config Q) : p (g.finish x) = h.finish (project p x) := by
    obtain ⟨b,l⟩ := x
    induction l with
    | nil => simp [finish,project]
    | cons a l ih =>
      simp only [project] at ih ⊢
      simp only [List.map_cons,finish,f.m,f.c,ih]
  have step (x : Config Q) (a : Letter A) :
      project p (g.read x a) = h.read (project p x) a := by
    cases a with
    | push => simp [project,read,f.e]
    | sym a => simp [read,project,f.m,fin,f.t]
    | pop =>
      obtain ⟨b,l⟩ := x
      cases l with
      | nil => simp [read,project,f.m,f.r]
      | cons a us => cases us <;> simp [read,project,f.m,f.w,appendBlock]
  have walk (x : Config Q) (l : List (Letter A)) :
      project p (g.run x l) = h.run (project p x) l := by
    induction l generalizing x with
    | nil => rfl
    | cons a l ih =>
      change project p (g.run (g.read x a) l) = h.run (h.read (project p x) a) l
      rw [ih,step]
  unfold eval
  rw [fin,walk]
  simp [project,f.e]

def compare [DecidableEq Q] [DecidableEq R] (abc : List A) (full : ∀ a, a ∈ abc)
    (states : List (Q × R)) (total : ∀ x, x ∈ states) : Bool :=
  !(g.pair h).nonzero ((g.pair h).saturate abc full states total)

theorem compare_correct [DecidableEq Q] [DecidableEq R] (abc : List A)
    (full : ∀ a, a ∈ abc) (states : List (Q × R)) (total : ∀ x, x ∈ states) :
    g.compare h abc full states total = true ↔
      ∀ u, g.accept (g.eval u) = h.accept (h.eval u) := by
  have eq (u : List (Letter A)) : (g.pair h).accept ((g.pair h).eval u) =
      (g.accept (g.eval u) ^^ h.accept (h.eval u)) := by
    have f := (g.pair h).mapEval g Prod.fst
      ⟨rfl,fun _ _ => rfl,fun _ => rfl,rfl,rfl,fun _ => rfl⟩ u
    have s := (g.pair h).mapEval h Prod.snd
      ⟨rfl,fun _ _ => rfl,fun _ => rfl,rfl,rfl,fun _ => rfl⟩ u
    exact (congrArg (fun x => g.accept x ^^ h.accept ((g.pair h).eval u).2) f).trans
      (congrArg (fun y => g.accept (g.eval u) ^^ h.accept y) s)
  have xor (a b : Bool) : ¬(a ^^ b) = true ↔ a = b := by cases a <;> cases b <;> decide
  simp only [compare,Bool.not_eq_true',← Bool.not_eq_true,nonzero_correct,not_exists,eq,xor]

/-- Simple instances. Both reject unmatched parentheses. One accepts
    any balanced input, the other rejects every nonempty pair. -/
def balanced (allow : Bool) : Algebra Unit Bool where
  one := true
  mul := (· && ·)
  assoc := by intros; simp [Bool.and_assoc]
  lid := by simp
  rid := by simp
  wrap b := allow && b
  left := false
  right := false
  lit _ := false
  accept := id

def test (b : Bool) :=
  (balanced true).compare (balanced b) [()] (by intro a;cases a;simp)
    [(true,true),(true,false),(false,true),(false,false)]
    (by rintro ⟨x,y⟩;cases x <;> cases y <;> decide)
#eval test true
#eval test false
#guard test true
#guard !(test false)
end Nested.Algebra
#print axioms Nested.Algebra.compare_correct
