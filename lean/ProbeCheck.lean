import Probes

namespace Branch.Factor
variable {A N : Type} [DecidableEq A] [DecidableEq N]

/-- A finite verifier for an XOR change of letters. A code is permitted
to depend on the two current symbols. -/
abbrev Code (N A : Type) := N → N → A → List (List A)

def checkCode (G : Grammar N A) (ns : List N) (abc : List A) (code : Code N A) : Bool :=
  ns.all fun i => ns.all fun j => abc.all fun a =>
    let bs := code i j a
    matchPoly (bs.flatten.map (fun x => [x])) [[a]] &&
    bs.all (fun b => decide ((norm (ask G (atom i) b)).length ≤ 1) &&
                     decide ((norm (ask G (atom j) b)).length ≤ 1))

omit [DecidableEq N] in
theorem reads_of_match (a : A) (bs : List (List A))
    (h : matchPoly (bs.flatten.map (fun x => [x])) [[a]] = true) : Reads bs a := by
  intro f
  have e := matching h (fun t => sum t f)
  have eq : bs.flatten = bs.flatMap id := by simp
  simpa only [eq,sum_map,sum_bind,id_eq,sum,Bool.xor_false] using e

omit [DecidableEq A] in
theorem resolves_of_norm (G : Grammar N A) (i : N) (b : List A)
    (h : (norm (ask G (atom i) b)).length ≤ 1) : Resolved G atom (atom i) b :=
  resolve_atom G i b _ h (same_match _ _ (fun f => (norm_sum _ f).symm))

theorem code_sound (G : Grammar N A) (ns : List N) (all : ∀ i, i ∈ ns)
    (abc : List A) (letters : ∀ a, a ∈ abc) (code : Code N A)
    (h : checkCode G ns abc code = true) : Probes G atom := by
  simp only [checkCode,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  intro i j a
  obtain ⟨m,k⟩ := h i (all i) j (all j) a (letters a)
  exact ⟨_,reads_of_match _ _ m,fun b hb =>
    ⟨resolves_of_norm _ _ _ (k b hb).1,resolves_of_norm _ _ _ (k b hb).2⟩⟩

theorem checked_compression (G : Grammar N A) (ns : List N) (all : ∀ i, i ∈ ns)
    (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc) (code : Code N A)
    (h : checkCode G ns abc code = true) (s t : List N) :
    Adic.Compressible (Adic.equations G abc ns) [Adic.embed s,Adic.embed t] :=
  compress proper_atoms (from_probes proper_atoms (code_sound G ns all abc letters code h))
    ns all abc nd letters ns all s t (atomic s) (atomic t)
end Branch.Factor
#print axioms Branch.Factor.checked_compression
