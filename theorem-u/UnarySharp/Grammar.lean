import Std

/-!
Unary grammars in the normal form of DeepSeek, REPORT §1.1.
A word is specified by its length. Rule sets have no duplicate productions.
The separate epsilon bit is read only at the start, never inside a tree.
-/
namespace UnarySharp

inductive Tree (V : Type) where
  | leaf
  | unit (b : V) (t : Tree V)
  | fork (b c : V) (u v : Tree V)

def Tree.size {V} : Tree V → Nat
  | leaf => 1
  | unit _ t => t.size
  | fork _ _ u v => u.size + v.size

theorem Tree.positive {V} (t : Tree V) : 0 < t.size := by
  induction t <;> simp only [size] <;> omega

structure Grammar (V : Type) where
  vars : List V
  cover : ∀ a, a ∈ vars
  distinct : vars.Nodup
  start : V
  epsilon : Bool
  term : V → Prop
  unit : V → V → Prop
  fork : V → V → V → Prop
  rank : V → Nat
  acyclic : ∀ a b, unit a b → rank b < rank a

namespace Grammar
variable {V : Type} (g : Grammar V)

def Valid (a : V) : Tree V → Prop
  | .leaf => g.term a
  | .unit b t => g.unit a b ∧ Valid b t
  | .fork b c u v => g.fork a b c ∧ Valid b u ∧ Valid c v

def Has (a : V) (n : Nat) := ∃ t, g.Valid a t ∧ t.size = n

def Accepts (n : Nat) := (n = 0 ∧ g.epsilon = true) ∨ g.Has g.start n

def Unique (a : V) :=
  ∀ ⦃u v : Tree V⦄, g.Valid a u → g.Valid a v → u.size = v.size → u = v

def Unambiguous := g.Unique g.start

/-- Contains an infinite arithmetic progression. The proof does not
require the theorem that every unary CFL is ultimately periodic. -/
def Large (a : V) := ∃ b d : Nat, 0 < d ∧ ∀ k, g.Has a (b + k*d)

def Wrap (a b : V) (d : Nat) := ∀ n, g.Has b n → g.Has a (n + d)

variable {g} {a b c : V} {d e n m : Nat}

theorem Has.pos (h : g.Has a n) : 0 < n := by
  obtain ⟨t,_,rfl⟩ := h
  exact t.positive

theorem Has.unit (h : g.unit a b) (x : g.Has b n) : g.Has a n := by
  obtain ⟨t,p,rfl⟩ := x
  exact ⟨.unit b t, ⟨h,p⟩, rfl⟩

theorem Has.fork (h : g.fork a b c) (x : g.Has b n) (y : g.Has c m) :
    g.Has a (n+m) := by
  obtain ⟨u,p,rfl⟩ := x
  obtain ⟨v,q,rfl⟩ := y
  exact ⟨.fork b c u v, ⟨h,p,q⟩, rfl⟩

theorem Unique.unit (h : g.Unique a) (r : g.unit a b) : g.Unique b := by
  intro u v x y z
  have eq := h (u := .unit b u) (v := .unit b v) ⟨r,x⟩ ⟨r,y⟩ z
  exact (Tree.unit.inj eq).2

theorem Unique.left (h : g.Unique a) (r : g.fork a b c) (hc : g.Has c m) :
    g.Unique b := by
  obtain ⟨t,p,_⟩ := hc
  intro u v x y z
  have eq := h (u := .fork b c u t) (v := .fork b c v t) ⟨r,x,p⟩ ⟨r,y,p⟩
    (by simp only [Tree.size,z])
  exact (Tree.fork.inj eq).2.2.1

theorem Unique.right (h : g.Unique a) (r : g.fork a b c) (hb : g.Has b n) :
    g.Unique c := by
  obtain ⟨t,p,_⟩ := hb
  intro u v x y z
  have eq := h (u := .fork b c t u) (v := .fork b c t v) ⟨r,p,x⟩ ⟨r,p,y⟩
    (by simp only [Tree.size,z])
  exact (Tree.fork.inj eq).2.2.2

theorem Unique.no_pair (h : g.Unique a) (r : g.fork a b c)
    (x : g.Large b) (y : g.Large c) : False := by
  obtain ⟨s,p,hp,u⟩ := x
  obtain ⟨t,q,hq,v⟩ := y
  obtain ⟨u₀,x₀,l₀⟩ := u 0
  obtain ⟨u₁,x₁,l₁⟩ := u q
  obtain ⟨v₀,y₀,k₀⟩ := v 0
  obtain ⟨v₁,y₁,k₁⟩ := v p
  have eq := h (u := .fork b c u₀ v₁) (v := .fork b c u₁ v₀)
    ⟨r,x₀,y₁⟩ ⟨r,x₁,y₀⟩ (by simp only [Tree.size,l₀,l₁,k₀,k₁,Nat.zero_mul,Nat.mul_comm q p]; omega)
  have := congrArg Tree.size (Tree.fork.inj eq).2.2.1
  have := Nat.mul_pos hq hp
  simp only [Nat.zero_mul] at l₀
  omega

theorem Wrap.trans (h : g.Wrap a b d) (k : g.Wrap b c e) : g.Wrap a c (e+d) := by
  intro n t
  rw [← Nat.add_assoc]
  exact h _ (k _ t)

theorem Wrap.large (h : g.Wrap a b d) (x : g.Large b) : g.Large a := by
  obtain ⟨s,p,hp,u⟩ := x
  exact ⟨s+d,p,hp,fun k => by rw [Nat.add_right_comm]; exact h _ (u k)⟩

theorem Wrap.loop (h : g.Wrap a a d) (hd : 0 < d) (x : g.Has a n) : g.Large a := by
  refine ⟨n,d,hd,?_⟩
  intro k
  induction k with
  | zero => simpa using x
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc]; exact h _ ih

theorem Wrap.first (h : g.fork a b c) (x : g.Has c m) : g.Wrap a b m :=
  fun _ y => Has.fork h y x

theorem Wrap.second (h : g.fork a b c) (x : g.Has b m) : g.Wrap a c m := by
  intro k y
  rw [Nat.add_comm]
  exact Has.fork h x y

theorem Wrap.down (h : g.Wrap a b d) (q : ¬g.Large a) : ¬g.Large b :=
  fun l => q (h.large l)

theorem Wrap.refl (g : Grammar V) (a : V) : g.Wrap a a 0 := fun _ t => t

/-- A non-pumpable root consumes one available variable at each binary
branch. Unit steps do not increase the yield. -/
theorem tree_bound (t : Tree V) (xs : List V) (valid : g.Valid a t)
    (short : ¬g.Large a)
    (cover : ∀ b d, g.Wrap a b d → b ∈ xs) :
    t.size ≤ 2^(xs.length-1) := by
  classical
  induction t generalizing a xs with
  | leaf => exact Nat.pow_pos (by decide)
  | unit b t ih =>
    have step : g.Wrap a b 0 := fun _ w => Has.unit valid.1 w
    exact ih xs valid.2 (step.down short) (fun c d h => cover c _ (step.trans h))
  | fork b c u v iu iv =>
    have left := Wrap.first valid.1 (show g.Has c v.size from ⟨v,valid.2.2,rfl⟩)
    have right := Wrap.second valid.1 (show g.Has b u.size from ⟨u,valid.2.1,rfl⟩)
    have drop {i : V} {p : Nat} (step : g.Wrap a i p) (pos : 0 < p) :
        ∀ j d, g.Wrap i j d → j ∈ xs.erase a := by
      intro j d w
      have reach := step.trans w
      have ne : j ≠ a := by
        intro eq
        subst j
        exact short (reach.loop (by omega) ⟨.fork b c u v,valid,rfl⟩)
      exact (List.mem_erase_of_ne ne).mpr (cover j _ reach)
    have lu := iu _ valid.2.1 (left.down short) (drop left v.positive)
    have lv := iv _ valid.2.2 (right.down short) (drop right u.positive)
    have ha := cover a _ (Wrap.refl g a)
    have pos := List.length_pos_of_mem (drop left v.positive b 0 (Wrap.refl g b))
    have size := List.length_erase_of_mem ha
    rw [show xs.length - 1 = ((xs.erase a).length-1)+1 by omega, Nat.pow_succ]
    simp only [Tree.size]
    omega

open Classical in
noncomputable def active (g : Grammar V) (a : V) : Bool :=
  decide (g.Large a ∧ g.Unique a)

noncomputable def big (g : Grammar V) := g.vars.filter g.active
noncomputable def rest (g : Grammar V) := g.vars.filter (fun i => !g.active i)
noncomputable def width (g : Grammar V) := 2^(g.rest.length-1)

theorem in_big : a ∈ g.big ↔ g.Large a ∧ g.Unique a := by
  simp [big,active,g.cover]

theorem in_rest (h : ¬g.Large a) : a ∈ g.rest := by
  simp [rest,active,g.cover,h]

theorem split_size (g : Grammar V) : g.big.length + g.rest.length = g.vars.length := by
  unfold big rest
  induction g.vars with
  | nil => rfl
  | cons a xs ih =>
    cases e : g.active a <;> simp [List.filter,e] <;> omega

theorem small_bound (h : ¬g.Large a) (x : g.Has a n) : n ≤ g.width := by
  obtain ⟨t,p,rfl⟩ := x
  exact tree_bound t _ p h fun _ _ w => in_rest (w.down h)

theorem width_pos (g : Grammar V) : 0 < g.width := Nat.pow_pos (by decide)

theorem rest_nonempty_aux (h : g.Unique a) (t : Tree V) (v : g.Valid a t)
    (long : 1 < t.size) : 0 < g.rest.length := by
  induction t generalizing a with
  | leaf => exact False.elim ((Nat.lt_irrefl 1) long)
  | unit b t ih => exact ih (h.unit v.1) v.2 long
  | fork b c u w =>
    by_cases l : g.Large b
    · exact List.length_pos_of_mem (in_rest (a := c) (fun r => h.no_pair v.1 l r))
    · exact List.length_pos_of_mem (in_rest l)

theorem rest_nonempty (h : g.Unique a) (l : g.Large a) : 0 < g.rest.length := by
  obtain ⟨s,p,pp,w⟩ := l
  obtain ⟨t,q,len⟩ := w 2
  exact rest_nonempty_aux h t q (by omega)

end Grammar
end UnarySharp
