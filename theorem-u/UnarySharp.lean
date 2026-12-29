import UnarySharp.Upper
import UnarySharp.Examples

/-! DeepSeek Theorem U. A unary word is identified with its length.
The grammar size limit n is per grammar. The cutoff is inclusive. -/
namespace UnarySharp

/-- No inequivalent pair needs a longer witness than D. -/
def Sufficient (n D : Nat) : Prop :=
  ∀ {V W : Type} (g : Grammar V) (h : Grammar W),
    g.vars.length ≤ n → h.vars.length ≤ n →
    g.Unambiguous → h.Unambiguous →
    (¬∀ i, g.Accepts i ↔ h.Accepts i) →
    ∃ i, i ≤ D ∧ ¬(g.Accepts i ↔ h.Accepts i)

/-- Both grammars have exactly n variables and their first difference
is at D. A single alphabet letter has only one word at each length. -/
def Attained (n D : Nat) : Prop :=
  ∃ g h : Grammar (Fin n),
    g.vars.length = n ∧ h.vars.length = n ∧
    g.Unambiguous ∧ h.Unambiguous ∧
    (∀ i, i < D → (g.Accepts i ↔ h.Accepts i)) ∧
    ¬(g.Accepts D ↔ h.Accepts D)

theorem sharpness {n : Nat} (hn : 2 ≤ n) : Attained n (bound n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [bound, Nat.add_sub_cancel]
  refine ⟨Doubling.family k false,Doubling.family k true,
    Doubling.count _ _,Doubling.count _ _,Doubling.unambiguous _ _,
    Doubling.unambiguous _ _,?_,Doubling.different k⟩
  intro i hi
  exact (Doubling.short hi).trans (Doubling.short hi).symm

/-- Exact sharp unary slice bound, including both directions. -/
theorem theorem_U (n : Nat) (hn : 2 ≤ n) :
    Sufficient n (3 * 2^(n-2)) ∧ Attained n (3 * 2^(n-2)) :=
  ⟨fun _ _ sg sh ug uh ne => distinguishing_word hn sg sh ug uh ne, sharpness hn⟩

/-- A number is a valid cutoff for all pairs precisely when it is
at least the sharp bound. -/
theorem optimal (n D : Nat) (hn : 2 ≤ n) :
    Sufficient n D ↔ 3 * 2^(n-2) ≤ D := by
  obtain ⟨s,g,h,sg,sh,ug,uh,early,last⟩ := theorem_U n hn
  constructor
  · intro m
    obtain ⟨i,le,ne⟩ := m g h (Nat.le_of_eq sg) (Nat.le_of_eq sh) ug uh
      (fun a => last (a _))
    have large : ¬ i < 3 * 2^(n-2) := fun lt => ne (early i lt)
    omega
  · intro le V W a b sa sb ua ub ne
    obtain ⟨i,hi,sep⟩ := s a b sa sb ua ub ne
    exact ⟨i,Nat.le_trans hi le,sep⟩

/-- The language-equivalence formulation on literal words over a singleton. -/
theorem word_cutoff {V W : Type} {n : Nat} (hn : 2 ≤ n)
    (g : Grammar V) (h : Grammar W)
    (sg : g.vars.length ≤ n) (sh : h.vars.length ≤ n)
    (ug : g.Unambiguous) (uh : h.Unambiguous) :
    (∀ w : List Unit, g.Accepts w.length ↔ h.Accepts w.length) ↔
      ∀ w : List Unit, w.length ≤ 3 * 2^(n-2) →
        (g.Accepts w.length ↔ h.Accepts w.length) := by
  refine ⟨fun all w _ => all w,?_⟩
  intro small w
  apply agree_all hn sg sh ug uh _ w.length
  intro i hi
  simpa using small (List.replicate i ()) (by simpa [bound] using hi)

end UnarySharp
