import Synchronous
import Delay

/-! A forest family outside the singleton detection criterion.
Each colour has a private leaf. All other tree productions are
arbitrary and may recursively use both forests and trees. -/
namespace Branch.Block.Forests
open Adic
variable {I K : Type} [DecidableEq I]

abbrev Body (I K : Type) := I → K → Poly (I ⊕ I)
abbrev T (i : I) : I ⊕ I := .inl i
abbrev F (i : I) : I ⊕ I := .inr i

def tree (R : Body I K) (i : I) : I ⊕ K → Poly (I ⊕ I)
  | .inl j => if i = j then [[]] else []
  | .inr a => R i a

def grammar (R : Body I K) : Grammar (I ⊕ I) (I ⊕ K)
  | .inl i,a => tree R i a
  | .inr i,a => tree R i a ++ (tree R i a).map (· ++ [F i])

def reader : Grammar (I ⊕ I) I
  | .inl i,j => if j = i then [[]] else []
  | .inr i,j => if j = i then [[],[F i]] else []

def blocks (i : I) : Poly (I ⊕ I) := [[T i]]

theorem forest (R : Body I K) (i : I) (w : List (I ⊕ K)) :
    run (grammar R) [F i] w =
    (run (grammar R) [T i] w ^^ run (grammar R) [T i,F i] w) := by
  cases w with
  | nil => rfl
  | cons a w => simp [run,step,F,T,grammar,sum_map,sum_append]

theorem choose (xs : List I) (nd : xs.Nodup) (i : I) (m : i ∈ xs) (f : I → Bool) :
    sum xs (fun j => if j = i then f j else false) = f i := by
  rw [sum_congr _ _ (fun j => decide (i = j) && f i) (by
    intro j _
    by_cases e : i = j
    · subst j;simp
    · simp [e,Ne.symm e]),sum_and,Delay.one_bit i xs nd m,Bool.true_and]

theorem model (R : Body I K) (xs : List I) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    Models (grammar R) reader blocks xs := by
  intro x w
  rw [law,sem_cons,sx]
  unfold image sem
  rw [sum_bind]
  cases x with
  | inl i =>
    rw [sum_congr _ _ (fun j => if j = i then run (grammar R) [T j] w else false) (by
      intro j _;by_cases e : j = i <;> simp [blocks,deriv,step,reader,e,times,sum]),
      choose xs nd i (all i)]
    exact Bool.xor_self _
  | inr i =>
    rw [sum_congr _ _ (fun j => if j = i then run (grammar R) [F j] w else false) (by
      intro j _;by_cases e : j = i
      · subst j;simp [blocks,deriv,step,reader,times,sum,forest]
      · simp [blocks,deriv,step,reader,e,times,sum]),choose xs nd i (all i)]
    exact Bool.xor_self _

theorem separate (R : Body I K) (xs : List I) (nd : xs.Nodup) :
    Separates (fun j => sem (grammar R) (blocks j)) xs := by
  intro c h
  obtain ⟨i,hi,e⟩ := h
  refine ⟨[.inl i],?_,?_⟩
  · intro j _ u v ne eq
    have l := congrArg List.length eq
    have pos : 0 < v.length := List.length_pos_iff.mpr ne
    simp at l
    have z : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u;rfl
  · rw [sum_congr _ _ (fun j => if j = i then c j else false) (by
      intro j _;by_cases a : j = i <;> simp [blocks,sem,sum,run,step,grammar,T,tree,a]),
      choose xs nd i hi,e]

theorem compress_all [DecidableEq K] (R : Body I K)
    (xs : List I) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (abc : List (I ⊕ K)) (nodup : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (s t : List (I ⊕ I)) :
    Compressible (equations (grammar R) abc (names xs xs)) [embed s,embed t] := by
  apply compress abc nodup letters _ (cover xs xs all all)
    (model R xs nd all) _ (separate R xs nd) _ s t
  · simp [Proper,blocks]
  · intro i _ x v hv
    cases x <;> simp [reader] at hv
    · rw [hv.2];simp
    · rcases hv.2 with rfl|rfl <;> simp

theorem hidden (R : Body I K) (i : I) : ¬Detect (grammar R) := by
  intro h
  let p : Poly (I ⊕ I) := [[F i],[T i]]
  have diff (w) : sem (grammar R) p w = run (grammar R) [T i,F i] w := by
    simp [p,sem,sum,forest,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  have live : ¬Vanish (grammar R) p := by
    intro z
    have e := z [.inl i,.inl i]
    rw [diff] at e
    simp [run,step,grammar,tree,T,F,sum] at e
  have atoms : Atoms p := by
    intro s hs
    simp [p] at hs;rcases hs with rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨w,clear,hit⟩ := h p atoms live
  have e := sample (lit (grammar R) [T i]) (lit (grammar R) [F i]) w []
    (clear (T i)) (by simp)
  rw [List.append_nil,← lit_cat] at e
  rw [diff] at hit
  change run (grammar R) [T i,F i] w = (_ && false) at e
  simp [hit] at e

end Branch.Block.Forests
#print axioms Branch.Block.Forests.compress_all
#print axioms Branch.Block.Forests.hidden
