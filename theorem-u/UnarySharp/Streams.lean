import Std

/-!
Dimension argument over GF(2). A list of d streams whose span is closed
under the forward shift is determined by its first d observations.
-/
namespace UnarySharp

abbrev Bits := Nat → Bool
def tail (x : Bits) : Bits := fun k => x (k+1)
def plus (x y : Bits) : Bits := fun k => x k ^^ y k

open Classical in
noncomputable def bit (p : Nat → Prop) : Bits := fun k => decide (p k)

@[simp] theorem bit_iff (p : Nat → Prop) (k : Nat) : bit p k = true ↔ p k := by
  simp [bit]

inductive Gen (xs : List Bits) : Bits → Prop
  | zero : Gen xs (fun _ => false)
  | one {x} : x ∈ xs → Gen xs x
  | add {x y} : Gen xs x → Gen xs y → Gen xs (plus x y)

def Stable (xs : List Bits) := ∀ x ∈ xs, Gen xs (tail x)

namespace Gen
variable {xs ys : List Bits} {x y : Bits}

theorem extend (h : Gen xs x) (sub : ∀ z ∈ xs, z ∈ ys) : Gen ys x := by
  induction h with
  | zero => exact zero
  | one hz => exact one (sub _ hz)
  | add _ _ a b => exact add a b

theorem shift (h : Gen xs x) (s : Stable xs) : Gen xs (tail x) := by
  induction h with
  | zero => exact zero
  | one hz => exact s _ hz
  | add _ _ a b => exact add a b

theorem by_iff (h : Gen xs x) (e : ∀ k, x k = true ↔ y k = true) :
    Gen xs y := by
  have : x = y := by
    funext k
    exact Bool.eq_iff_iff.mpr (e k)
  exact this ▸ h

/-- A disjoint union of available streams is their XOR. Repetitions
in the enumerating list are harmless. -/
theorem union {I : Type} (ls : List I) (p : I → Prop) (f : I → Bits)
    (have_f : ∀ i, p i → Gen xs (f i))
    (sep : ∀ i j k, p i → p j → f i k = true → f j k = true → i = j) :
    Gen xs (bit (fun k => ∃ i ∈ ls, p i ∧ f i k = true)) := by
  classical
  induction ls with
  | nil =>
    apply (zero (xs := xs)).by_iff
    simp
  | cons i ls ih =>
    by_cases hi : i ∈ ls
    · apply ih.by_iff
      intro k
      simp only [bit_iff,List.mem_cons]
      constructor
      · rintro ⟨j,hj,w⟩; exact ⟨j,.inr hj,w⟩
      · rintro ⟨j,rfl|hj,w⟩
        · exact ⟨_,hi,w⟩
        · exact ⟨j,hj,w⟩
    by_cases hp : p i
    · apply ((have_f i hp).add ih).by_iff
      intro k
      let q := fun t => ∃ j ∈ ls, p j ∧ f j t = true
      have ex : (∃ j ∈ i :: ls, p j ∧ f j k = true) ↔ f i k = true ∨ q k := by
        simp [q,hp]
      rw [bit_iff, ex]
      change (f i k ^^ bit q k) = true ↔ _
      cases hx : f i k with
      | false => simp
      | true =>
        have no : ¬ q k := by
          rintro ⟨j,hj,pj,hf⟩
          exact hi ((sep i j k hp pj hx hf).symm ▸ hj)
        have e : bit q k = false := by simp [bit,no]
        simp [e]
    · apply ih.by_iff
      intro k
      simp [hp]

theorem head (h : Gen xs x) (hz : ∀ z ∈ xs, z 0 = false) : x 0 = false := by
  induction h with
  | zero => rfl
  | one hx => exact hz _ hx
  | add _ _ a b => simp [plus,a,b]

def project (p x : Bits) : Bits := fun k => x (k+1) ^^ (x 0 && p (k+1))

theorem proj (p : Bits) (top : p 0 = true) (s : List Bits) (h : Gen xs x)
    (drop : ∀ z ∈ xs, z = p ∨ z ∈ s) : Gen (s.map (project p)) (project p x) := by
  induction h with
  | zero =>
    apply (zero (xs := s.map (project p))).by_iff
    simp [project]
  | one hz =>
    rcases drop _ hz with eq | mem
    · rw [eq]
      apply (zero (xs := s.map (project p))).by_iff
      simp [project,top]
    · exact one (List.mem_map_of_mem mem)
  | @add a b _ _ ha hb =>
    apply (ha.add hb).by_iff
    intro k
    simp only [plus,project]
    cases a 0 <;> cases b 0 <;> cases a (k+1) <;> cases b (k+1) <;>
      cases p (k+1) <;> decide

end Gen

def First (x : Bits) (n : Nat) := x n = true ∧ ∀ i, i < n → x i = false

/-- A triangular array of observations has at least as many generators
as different positions of the first nonzero entry. -/
theorem triangular (xs : List Bits) (n : Nat)
    (rows : ∀ i, i < n → ∃ x, Gen xs x ∧ First x i) : n ≤ xs.length := by
  classical
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    obtain ⟨y,hy,fy⟩ := rows 0 (by omega)
    have pick : ∃ p ∈ xs, p 0 = true := by
      apply Classical.byContradiction
      intro bad
      have z := hy.head (fun p hp => Bool.eq_false_iff.mpr (fun e => bad ⟨p,hp,e⟩))
      have := fy.1
      simp [z] at this
    obtain ⟨p,hp,top⟩ := pick
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hp
    have less : n ≤ ((l ++ r).map (Gen.project p)).length := by
      apply ih
      intro i hi
      obtain ⟨x,hx,fx⟩ := rows (i+1) (by omega)
      have keep : ∀ z ∈ l ++ p :: r, z = p ∨ z ∈ l ++ r := by
        simp only [List.mem_append,List.mem_cons]
        intro z h
        rcases h with a|b|c
        · exact .inr (.inl a)
        · exact .inl b
        · exact .inr (.inr c)
      refine ⟨_,hx.proj p top (l++r) keep,?_⟩
      have eq : Gen.project p x = tail x := by
        funext k
        simp [Gen.project,tail,fx.2 0 (by omega)]
      rw [eq]
      exact ⟨fx.1,fun j hj => fx.2 (j+1) (by omega)⟩
    simp only [List.length_map,List.length_append,List.length_cons] at *
    omega

theorem cutoff {xs : List Bits} {x : Bits} (s : Stable xs) (h : Gen xs x)
    (small : ∀ k, k < xs.length → x k = false) : ∀ k, x k = false := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases e : x k with
    | false => rfl
    | true =>
      have shifts (d : Nat) : Gen xs (fun j => x (j+d)) := by
        induction d with
        | zero => exact h
        | succ d hd =>
          have t := hd.shift s
          change Gen xs (fun j => x (j+1+d)) at t
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t
      have le : k+1 ≤ xs.length := by
        apply triangular
        intro i hi
        refine ⟨_,shifts (k-i),?_,?_⟩
        · simpa [show i+(k-i) = k by omega] using e
        · intro j hj
          exact ih _ (by omega)
      have := small k (by omega)
      simp [e] at this

end UnarySharp
