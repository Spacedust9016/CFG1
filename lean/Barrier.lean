import Bound

namespace Spine

/-- An attempted extension that treats an arbitrary second recursive
    nonterminal as a finite-state right factor cannot work. Even the
    uniquely parsed language of F → a F b | ε violates Size. -/
theorem noFiniteModes (t : Aff Bool Unit Unit)
    (impulse : ∀ w, t.op (root (fun _ => true)) w () = true ↔
       ∃ n, w = List.replicate n true ++ List.replicate n false)
    (m : Nat) : ¬ Size t m := by
  intro h
  obtain ⟨M,hm,hz,_,hc⟩ := h
  let F := t.op (root (fun _ => true))
  have first : sub F true ∈ M := by
    obtain ⟨r,hr,e⟩ := hc _ hz (root (fun _ => true)) true
    have eh : sub (root (fun _ => true) : S Bool Unit) true = zero := rfl
    rw [addz,eh,t.lin.zmap,zadd] at e
    exact e.symm ▸ hr
  have reach (n : Nat) : (fun w => F (List.replicate (n+1) true ++ w)) ∈ M := by
    induction n with
    | zero => exact first
    | succ n ih =>
      have e := Closed.deriv t.lin hc _ ih true
      rw [List.replicate_succ']
      simp only [List.append_assoc]
      exact e
  obtain ⟨w,hw,e⟩ := shortMode M (Closed.deriv t.lin hc) _ (reach m)
    (List.replicate (m+1) false) ((impulse _).mpr ⟨_,rfl⟩)
  obtain ⟨n,en⟩ := (impulse _).mp e
  have ht := congrArg (List.count true) en
  have hf := congrArg (List.count false) en
  simp [List.count_append,List.count_replicate] at ht hf
  have := List.count_le_length (a := false) (l := w)
  omega

end Spine
#print axioms Spine.noFiniteModes
