import UnarySharp.Recurrence

namespace UnarySharp

/-- Inclusive upper bound on the first distinguishing length. -/
def bound (n : Nat) := 3 * 2^(n-2)

variable {V W : Type} {g : Grammar V} {h : Grammar W} {n : Nat}

theorem pow_linear (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

namespace Grammar

theorem accept_row (g : Grammar V) (L i : Nat) :
    g.row g.start (L+1) i = true ↔ g.Accepts (L+1+i) := by
  rw [row_iff,Accepts]
  simp

theorem budget (g : Grammar V) (hn : 2 ≤ n) (size : g.vars.length ≤ n)
    (u : g.Unambiguous) :
    ∃ cost dim : Nat, cost + dim ≤ 2*2^(n-2) ∧ dim ≤ 2^(n-2) ∧
      ∀ L, cost ≤ L → ∃ xs, xs.length = dim ∧ Stable xs ∧ Gen xs (g.row g.start (L+1)) := by
  have size_split := g.split_size
  by_cases inf : g.Large g.start
  · have r := List.length_pos_of_mem (in_big.mpr ⟨inf,show g.Unique g.start from u⟩)
    have f := rest_nonempty u inf
    have le : g.big.length * g.width ≤ 2^(n-2) := by
      have aux := pow_linear (g.big.length-1)
      rw [Nat.sub_add_cancel r] at aux
      apply Nat.le_trans (Nat.mul_le_mul_right g.width aux)
      unfold width
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have w : g.width ≤ 2^(n-2) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨g.width,g.big.length * g.width,by omega,le,?_⟩
    intro L hl
    exact ⟨g.window L,window_length _ _,window_stable hl,
      Gen.one (window_mem u inf (by omega) (by have := width_pos g; omega))⟩
  · have w : g.width ≤ 2*2^(n-2) := by
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨g.width,0,by omega,Nat.zero_le _,?_⟩
    intro L hl
    refine ⟨[],rfl,by simp [Stable],?_⟩
    apply (Gen.zero (xs := [])).by_iff
    intro i
    rw [row_iff]
    have no : ¬g.Has g.start (L+1+i) := fun x => by have := small_bound inf x; omega
    simp [no]

end Grammar

theorem Stable.join {xs ys : List Bits} (a : Stable xs) (b : Stable ys) : Stable (xs++ys) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact (a x h).extend (fun _ m => List.mem_append.mpr (.inl m))
  · exact (b x h).extend (fun _ m => List.mem_append.mpr (.inr m))

theorem plus_false (x y : Bits) (k : Nat) :
    plus x y k = false ↔ (x k = true ↔ y k = true) := by
  unfold plus
  cases x k <;> cases y k <;> decide

/-- Theorem U, upper half. The starts may use unrelated variable types. -/
theorem agree_all (hn : 2 ≤ n) (sg : g.vars.length ≤ n) (sh : h.vars.length ≤ n)
    (ug : g.Unambiguous) (uh : h.Unambiguous)
    (small : ∀ i, i ≤ bound n → (g.Accepts i ↔ h.Accepts i)) :
    ∀ i, g.Accepts i ↔ h.Accepts i := by
  obtain ⟨a,d,ad,ld,A⟩ := g.budget hn sg ug
  obtain ⟨b,e,be,le,B⟩ := h.budget hn sh uh
  let L := max a b
  have fits : L+d+e ≤ bound n := by unfold bound L; omega
  obtain ⟨xs,lx,sx,x⟩ := A L (by unfold L; omega)
  obtain ⟨ys,ly,sy,y⟩ := B L (by unfold L; omega)
  have diff : Gen (xs++ys) (plus (g.row g.start (L+1)) (h.row h.start (L+1))) :=
    (x.extend (ys := xs++ys) (fun _ m => List.mem_append.mpr (.inl m))).add
      (y.extend (fun _ m => List.mem_append.mpr (.inr m)))
  have full := cutoff (sx.join sy) diff (by
    intro k hk
    rw [plus_false,g.accept_row,h.accept_row]
    rw [List.length_append,lx,ly] at hk
    exact small _ (by omega))
  intro i
  by_cases test : i ≤ bound n
  · exact small i test
  have z := full (i-(L+1))
  rw [plus_false,g.accept_row,h.accept_row,
    show L+1+(i-(L+1)) = i by omega] at z
  exact z

theorem distinguishing_word (hn : 2 ≤ n)
    (sg : g.vars.length ≤ n) (sh : h.vars.length ≤ n)
    (ug : g.Unambiguous) (uh : h.Unambiguous)
    (ne : ¬∀ i, g.Accepts i ↔ h.Accepts i) :
    ∃ i, i ≤ bound n ∧ ¬(g.Accepts i ↔ h.Accepts i) := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply agree_all hn sg sh ug uh
  intro i hi
  exact Classical.byContradiction (fun x => no ⟨i,hi,x⟩)

end UnarySharp
