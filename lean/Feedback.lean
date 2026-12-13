import Unmarked

/-! Solve Y = X + R(Y), where the right multiplier R has zero
    feedthrough. No choice or oracle is used in the program. -/
namespace Spine
variable {A I : Type}

def Strict (r : S A I → S A I) := ∀ x, r x [] = z

def undo (r : S A I → S A I) (x : S A I) : S A I
  | [] => x []
  | a::w => undo r (add (sub x a) (sub (r (root (x []))) a)) w

theorem undo_eq (r : S A I → S A I) (hr : Lin r) (hs : Strict r) (x : S A I) :
    add (undo r x) (r (undo r x)) = x := by
  funext w i
  induction w generalizing x with
  | nil => simp [add,hs _,undo,z]
  | cons a w ih =>
    have ee : sub (undo r x) a =
        undo r (add (sub x a) (sub (r (root (x []))) a)) := by funext u;rw [sub,undo]
    unfold add
    rw [hr.recEq,ee,undo,undo]
    have e := (ih (add (sub x a) (sub (r (root (x []))) a)))
    change (_ ^^ _) = (x (a::w) i ^^ r (root (x [])) (a::w) i) at e
    rw [Bool.xor_left_comm, e]
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem undo_unique (r : S A I → S A I) (hr : Lin r) (hs : Strict r)
    (y x : S A I) (h : add y (r y) = x) : undo r x = y := by
  funext w
  induction w generalizing y x with
  | _ =>
    subst x
    have e0 : add y (r y) [] = y [] := by funext j;simp [add,hs _,z]
    rw [undo,e0]
    try
      rename_i a w ih
      apply ih (sub y a)
      funext u i
      simp only [add,sub,hr.recEq y a u i]
      simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem undo_lin (r : S A I → S A I) (hr : Lin r) (hs : Strict r) : Lin (undo r) where
  plus x y := by
    apply undo_unique r hr hs
    rw [hr.plus]
    conv => rhs; rw [← undo_eq r hr hs x,← undo_eq r hr hs y]
    funext w i; simp [add,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  empty x e := by rw [undo,e]
  branch x e a := by
    have rz : (root z : S A I) = zero := by funext w;cases w <;> rfl
    funext w
    rw [sub,undo,e,rz,hr.zmap]
    exact congrArg (fun s => undo r s w) (addz _)

theorem undoSize (r : S A I → S A I) (hr : Lin r) (hs : Strict r) {m : Nat}
    (h : Size (Aff.linear r hr) m) :
    Size (Aff.linear (undo r) (undo_lin r hr hs)) m := by
  obtain ⟨M,hm,hz,_,hc⟩ := h
  have zmem : zero ∈ M.map (undo r) := List.mem_map.mpr ⟨_,hz,(undo_lin r hr hs).zmap⟩
  refine ⟨M.map (undo r),by simpa,zmem,zmem,?_⟩
  intro b hb x a
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  let y := undo r (add x u)
  obtain ⟨s,hs',e⟩ := hc u hu y a
  refine ⟨_,List.mem_map.mpr ⟨_,hs',rfl⟩,?_⟩
  change sub (add (undo r x) (undo r u)) a = add (undo r (sub x a)) (undo r s)
  rw [← (undo_lin r hr hs).plus,← (undo_lin r hr hs).plus]
  symm
  apply undo_unique r hr hs (sub y a)
  have eq : add y (r y) = add x u := undo_eq r hr hs _
  change sub (add (r y) u) a = add (r (sub y a)) s at e
  funext w i
  have h1 := congrFun (congrFun eq (a::w)) i
  have h2 := congrFun (congrFun e w) i
  simp only [sub,add] at h1 h2 ⊢
  have aux (a b c d e f : Bool) (h : (a ^^ b) = (c ^^ d)) (j : (b ^^ d) = (e ^^ f)) :
      (a ^^ e) = (c ^^ f) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all
  exact aux _ _ _ _ _ _ h1 h2

theorem strict_causal {r : S A I → S A I} (hr : Lin r) (hs : Strict r) {x y : S A I}
    {m : Nat} (he : Agree x y m) : Agree (r x) (r y) (m+1) := by
  intro w
  induction w generalizing m x y with
  | nil => intro _;rw [hs _,hs _]
  | cons a w ih =>
    intro h
    have hc : Agree (sub x a) (sub y a) (m-1) := by
      intro v hv;exact he (a::v) (by simp;omega)
    have e0 := he [] (by simp at *;omega)
    have ew := ih hc (by simp at h;omega)
    funext j
    rw [hr.recEq x,hr.recEq y,e0,ew]
end Spine
