import UnarySharp.Grammar
import UnarySharp.Streams

namespace UnarySharp

/-- Choices for a long parse. In a fork, d is the length of the
non-pumpable sibling. The other child carries the remaining length. -/
inductive Move (V : Type) where
  | unit (b : V)
  | left (b c : V) (d : Nat)
  | right (b c : V) (d : Nat)

variable {V : Type}

def Move.child : Move V → V
  | unit b | left b _ _ | right _ b _ => b

def Move.cost : Move V → Nat
  | unit _ => 0
  | left _ _ d | right _ _ d => d

namespace Grammar
variable (g : Grammar V)

def Allowed (a : V) : Move V → Prop
  | .unit b => g.unit a b
  | .left b c d => g.fork a b c ∧ g.Large b ∧ ¬g.Large c ∧ g.Has c d
  | .right b c d => g.fork a b c ∧ ¬g.Large b ∧ g.Large c ∧ g.Has b d

def Plays (e : Move V) (n : Nat) :=
  ∃ m, g.Has e.child m ∧ n = m + e.cost

open Classical in
noncomputable def tag : Tree V → Option (Move V)
  | .leaf => none
  | .unit b _ => some (.unit b)
  | .fork b c u v =>
    if g.Large b then some (.left b c v.size) else some (.right b c u.size)

noncomputable def moves : List (Move V) :=
  g.vars.flatMap fun b => Move.unit b :: (g.vars.flatMap fun c =>
    (List.range (g.width+1)).flatMap fun d => [.left b c d,.right b c d])

variable {g} {a : V} {n : Nat} {e : Move V}

theorem Allowed.listed (h : g.Allowed a e) : e ∈ g.moves := by
  cases e with
  | unit b =>
    exact List.mem_flatMap.mpr ⟨b,g.cover b,List.mem_cons.mpr (.inl rfl)⟩
  | left b c d =>
    have le := small_bound h.2.2.1 h.2.2.2
    exact List.mem_flatMap.mpr ⟨b,g.cover b,List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨c,g.cover c,List.mem_flatMap.mpr
        ⟨d,List.mem_range.mpr (by omega),by simp⟩⟩))⟩
  | right b c d =>
    have le := small_bound h.2.1 h.2.2.2
    exact List.mem_flatMap.mpr ⟨b,g.cover b,List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨c,g.cover c,List.mem_flatMap.mpr
        ⟨d,List.mem_range.mpr (by omega),by simp⟩⟩))⟩

theorem Allowed.realize (h : g.Allowed a e) (p : g.Plays e n) :
    ∃ t, g.Valid a t ∧ t.size = n ∧ g.tag t = some e := by
  obtain ⟨m,⟨t,v,rfl⟩,rfl⟩ := p
  cases e with
  | unit b => exact ⟨.unit b t,⟨h,v⟩,rfl,rfl⟩
  | left b c d =>
    obtain ⟨u,w,rfl⟩ := h.2.2.2
    exact ⟨.fork b c t u,⟨h.1,v,w⟩,rfl,by simp [tag,h.2.1]⟩
  | right b c d =>
    obtain ⟨u,w,rfl⟩ := h.2.2.2
    exact ⟨.fork b c u t,⟨h.1,w,v⟩,Nat.add_comm _ _,by simp [tag,h.2.1]⟩

theorem Unique.separate (h : g.Unique a) (e f : Move V) (n : Nat)
    (p : g.Allowed a e) (q : g.Allowed a f) (x : g.Plays e n) (y : g.Plays f n) :
    e = f := by
  obtain ⟨t,v,lt,st⟩ := p.realize x
  obtain ⟨u,w,lu,su⟩ := q.realize y
  have eq := h v w (lt.trans lu.symm)
  rw [eq,su] at st
  exact (Option.some.inj st).symm

theorem long_parse (h : g.Unique a) (hn : 2*g.width < n) (x : g.Has a n) :
    ∃ e, g.Allowed a e ∧ g.Plays e n := by
  obtain ⟨t,v,rfl⟩ := x
  cases t with
  | leaf =>
    have := width_pos g
    simp only [Tree.size] at hn
    omega
  | unit b t => exact ⟨.unit b,v.1,t.size,⟨t,v.2,rfl⟩,rfl⟩
  | fork b c t u =>
    have ht : g.Has b t.size := ⟨t,v.2.1,rfl⟩
    have hu : g.Has c u.size := ⟨u,v.2.2,rfl⟩
    by_cases hb : g.Large b
    · exact ⟨.left b c u.size,⟨v.1,hb,h.no_pair v.1 hb,hu⟩,t.size,ht,rfl⟩
    by_cases hc : g.Large c
    · exact ⟨.right b c t.size,⟨v.1,hb,hc,ht⟩,u.size,hu,Nat.add_comm _ _⟩
    have := small_bound hb ht
    have := small_bound hc hu
    simp only [Tree.size] at hn
    omega

noncomputable def row (g : Grammar V) (a : V) (offset : Nat) : Bits :=
  bit fun k => g.Has a (offset+k)

@[simp] theorem row_iff (g : Grammar V) (a : V) (t k : Nat) :
    g.row a t k = true ↔ g.Has a (t+k) := bit_iff _ _

noncomputable def window (g : Grammar V) (L : Nat) : List Bits :=
  g.big.flatMap fun a => (List.range g.width).map (fun i => g.row a (L+1+i))

theorem window_length (g : Grammar V) (L : Nat) :
    (g.window L).length = g.big.length * g.width := by
  unfold window
  induction g.big with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem window_mem {L t : Nat} (u : g.Unique a) (x : g.Large a)
    (lo : L < t) (hi : t ≤ L + g.width) : g.row a t ∈ g.window L := by
  apply List.mem_flatMap.mpr
  refine ⟨a,in_big.mpr ⟨x,u⟩, List.mem_map.mpr ⟨t-(L+1),List.mem_range.mpr (by omega),?_⟩⟩
  rw [show L+1+(t-(L+1)) = t by omega]

/-- Advancing one long row by expanding its possible root rules. -/
theorem advance {L : Nat} (hl : g.width ≤ L) (u : g.Unique a)
    (recUnit : ∀ b, g.unit a b → Gen (g.window L) (g.row b (L+g.width+1))) :
    Gen (g.window L) (g.row a (L+g.width+1)) := by
  let T := L+g.width+1
  let f := fun (e : Move V) => bit fun k => g.Plays e (T+k)
  have single (e : Move V) (h : g.Allowed a e) : Gen (g.window L) (f e) := by
    have base : Gen (g.window L) (g.row e.child (T-e.cost)) := by
      cases e with
      | unit b => exact recUnit b h
      | left b c d =>
        have lo := h.2.2.2.pos
        have hi := small_bound h.2.2.1 h.2.2.2
        exact Gen.one (window_mem (u.left h.1 h.2.2.2) h.2.1
          (by simp only [T,Move.cost]; omega) (by simp only [T,Move.cost]; omega))
      | right b c d =>
        have lo := h.2.2.2.pos
        have hi := small_bound h.2.1 h.2.2.2
        exact Gen.one (window_mem (u.right h.1 h.2.2.2) h.2.2.1
          (by simp only [T,Move.cost]; omega) (by simp only [T,Move.cost]; omega))
    have bound : e.cost ≤ T := by
      cases e with
      | unit => exact Nat.zero_le _
      | left =>
        have := small_bound h.2.2.1 h.2.2.2
        simp only [Move.cost,T]; omega
      | right =>
        have := small_bound h.2.1 h.2.2.2
        simp only [Move.cost,T]; omega
    apply base.by_iff
    intro k
    simp only [row_iff,f,bit_iff,Plays]
    constructor
    · exact fun x => ⟨_,x,by omega⟩
    · rintro ⟨m,x,eq⟩
      rw [show T-e.cost+k = m by omega]
      exact x
  have sep : ∀ e e' k, g.Allowed a e → g.Allowed a e' →
      f e k = true → f e' k = true → e = e' := by
    intro e e' k p q x y
    exact u.separate e e' (T+k) p q ((bit_iff _ _).mp x) ((bit_iff _ _).mp y)
  apply (Gen.union g.moves (g.Allowed a) f single sep).by_iff
  intro k
  simp only [bit_iff,f,row_iff]
  constructor
  · rintro ⟨e,_,he,play⟩
    obtain ⟨t,v,sz,_⟩ := he.realize play
    exact ⟨t,v,sz⟩
  · intro p
    obtain ⟨e,he,play⟩ := long_parse u (by omega) p
    exact ⟨e,he.listed,he,play⟩

theorem boundary {L : Nat} (hl : g.width ≤ L) (u : g.Unique a) :
    Gen (g.window L) (g.row a (L+g.width+1)) := by
  suffices ∀ r b, g.rank b < r → g.Unique b →
      Gen (g.window L) (g.row b (L+g.width+1)) from
    this _ a (Nat.lt_succ_self _) u
  intro r
  induction r with
  | zero => intro b h; omega
  | succ r ih =>
    intro b h v
    apply advance hl v
    intro c p
    exact ih c (by have := g.acyclic b c p; omega) (v.unit p)

theorem window_stable {L : Nat} (h : g.width ≤ L) : Stable (g.window L) := by
  intro z hz
  obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,u⟩ := in_big.mp ha
  have l := List.mem_range.mp hi
  have shift (t : Nat) : tail (g.row a t) = g.row a (t+1) := by
    funext k
    exact Bool.eq_iff_iff.mpr (by change g.row a t (k+1) = true ↔ _
                                  rw [row_iff,row_iff,show t+(k+1) = t+1+k by omega])
  rw [shift]
  by_cases endRow : i+1 = g.width
  · rw [show L+1+i+1 = L+g.width+1 by omega]
    exact boundary h u
  · exact Gen.one (window_mem u x (by omega) (by omega))

end Grammar
end UnarySharp
