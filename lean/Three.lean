import Generated

/-! Unconditional compression for two variables and arbitrary stack
queries. For a query between single variables, three variables in the
joint grammar suffice. The query itself reduces the generator count. -/
namespace Branch.Two
open Adic
variable {N A : Type}

def letters (g : Bool → N) (i : Bool) : Poly N := [[g i]]

theorem rename_stack (g : Bool → N) (s : List Bool) :
    stack (letters g) s = [s.map g] := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [stack,letters,ih,times]

theorem rename_poly (g : Bool → N) (p : Poly Bool) :
    subst (letters g) p = p.map (List.map g) := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [subst,List.flatMap_cons,rename_stack,List.singleton_append] at *
                   rw [ih,List.map_cons]

theorem by_symbols (G : Grammar N A) (g : Bool → N)
    (h : ∀ i, ∃ j, lit G [g j] = lit G [i]) : Generated G := by
  classical
  let S := fun i => [[Classical.choose (h i)]]
  refine ⟨letters g,fun _ => rfl,S,?_⟩
  intro i;unfold S
  rw [sub_single,stack_one,letters,sem_single]
  exact Classical.choose_spec (h i)

theorem binary_basis (G : Grammar Bool A) : FiniteBasis G :=
  basis G [false,true] (by decide) (by_symbols G id (fun i => ⟨i,rfl⟩))

theorem close_to_parity [DecidableEq A] (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns) (s t : List N)
    (h : ClosedIdeal (equations G abc ns) [embed s,embed t]) : lit G s = lit G t := by
  have vanish := (kernel_closure _ _ (literal G) abc nd letters _ (cover ns abc all letters)
    [embed s,embed t]).mpr h
  funext w
  have z := vanish w
  simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z
  rw [lit,lit,run_parity,run_parity]
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z

variable [DecidableEq A]

theorem binary_compression (G : Grammar Bool A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc) (s t : List Bool) :
    Compressible (equations G abc [false,true]) [embed s,embed t] :=
  compress_basis_parity G abc nd full [false,true] (by decide) s t (binary_basis G)

variable [DecidableEq N]

theorem conditional_generators (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns) (s t : List N)
    (h : lit G s = lit G t → Generated G) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  intro d
  have gen := h (close_to_parity G abc nd full ns all s t d)
  exact compress_basis_parity G abc nd full ns all s t (basis G ns all gen) d

/-- The third variable can be any polynomial expression when the query
holds. This includes queries against a whole stack of the other two. -/
theorem eliminate_one (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns) (x : N) (g : Bool → N)
    (cover3 : ∀ i, i = x ∨ ∃ j, g j = i) (u : List Bool) :
    Compressible (equations G abc ns) [embed [x],embed (u.map g)] := by
  apply conditional_generators G abc nd full ns all
  intro e
  classical
  have rep (i : N) : ∃ s, lit G (List.map g s) = lit G [i] := by
    rcases cover3 i with rfl|⟨j,rfl⟩
    · exact ⟨u,e.symm⟩
    · exact ⟨[j],rfl⟩
  refine ⟨letters g,fun _ => rfl,fun i => [Classical.choose (rep i)],?_⟩
  intro i
  rw [sub_single,rename_stack,sem_single];exact Classical.choose_spec (rep i)

theorem three_compression (G : Grammar (Fin 3) A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (x y : Fin 3) :
    Compressible (equations G abc [0,1,2]) [embed [x],embed [y]] := by
  by_cases e : x = y
  · subst y
    intro _
    exact (guard_iff_check _ _).mpr ⟨[⟨[embed [x],embed [x]],[],[]⟩],by
      simp [checkGuard,combine]
      exact same_match _ _ (by intro f;simp [sum])⟩
  · have any : ∀ i j : Fin 3, i ≠ j → ∀ k : Fin 3, k = i ∨ k = j ∨ k = 0 - (i+j) := by
      decide
    let z : Fin 3 := 0 - (x+y)
    have cover3 : ∀ k : Fin 3, k = x ∨ k = y ∨ k = z := any x y e
    let g := fun b : Bool => if b then z else y
    have c : ∀ k, k = x ∨ ∃ b, g b = k := by
      intro k
      rcases cover3 k with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr ⟨false,rfl⟩
      · exact .inr ⟨true,rfl⟩
    exact eliminate_one G abc nd full [0,1,2] (by decide) x g c [false]

def decideThree (G : Grammar (Fin 3) A)
    (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (x y : Fin 3) (hx : Unique G [x]) (hy : Unique G [y]) :
    Decidable (∀ w, Language G [x] w ↔ Language G [y] w) :=
  decideGuard G abc nd full [0,1,2] (by decide) [x] [y] hx hy
    (three_compression G abc nd full x y)

end Branch.Two
#print axioms Branch.Two.binary_basis
#print axioms Branch.Two.three_compression
#print axioms Branch.Two.decideThree
