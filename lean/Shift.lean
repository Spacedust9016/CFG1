import Forest

/-! A noncommuting model of the forest equations. Over binary streams
left shift L and zero-filled right shift R satisfy LR = 1 but RL ≠ 1.
Set T = 1 + L and X = 1 + R. This witnesses that even an unlimited
number of ordinary contexts of the defining equations cannot prove XT = TX. -/
namespace Forest.Shift
open Branch Branch.Adic

abbrev V := Nat → Bool
abbrev N := Bool ⊕ Bool
def zero : V := fun _ => false
def left (v : V) : V := fun n => v n ^^ v (n+1)
def right (v : V) : V
  | 0 => v 0
  | n+1 => v (n+1) ^^ v n

def act : N → V → V
  | .inl false | .inr false => left
  | .inl true => right
  | .inr true => fun _ => zero

def applyStack (s : List N) (v : V) := s.foldr act v

theorem act_zero (i : N) : act i zero = zero := by
  funext n;cases i with
  | inl b | inr b => cases b <;> cases n <;> rfl

def eval (q : Poly N) (v : V) : V := fun n => sum q (fun s => applyStack s v n)

theorem distribute (q : Poly N) (v : V) (i : N) :
    eval (q.map (i :: ·)) v = act i (eval q v) := by
  funext n
  unfold eval
  rw [sum_map]
  cases i with
  | inl b =>
    cases b <;> cases n <;> simp [applyStack,act,left,right,sum_xor]
  | inr b =>
    cases b <;> simp [applyStack,act,left,zero,sum_xor,sum_zero]

theorem shift_context (q : Poly N) (h : ∀ v, eval q v = zero)
    (l r : List N) (v : V) : eval (inside l q r) v = zero := by
  induction l with
  | nil =>
    funext n
    have e := congrFun (h (applyStack r v)) n
    simpa [eval,inside,sum_map,applyStack,List.foldr_append] using e
  | cons i l ih =>
    have e : inside (i::l) q r = (inside l q r).map (i :: ·) := by
      simp [inside,List.map_map,Function.comp_def]
    rw [e,distribute,ih,act_zero]

theorem annihilates (u : List (Use N)) (v : V)
    (ok : ∀ q ∈ rs, ∀ w, eval q w = zero) : eval (combine rs u) v = zero := by
  funext n
  unfold eval combine
  rw [sum_bind]
  apply sum_zero
  intro t
  cases e : rs[t.index]? with
  | none => rfl
  | some q => exact congrFun (shift_context _ (ok q (List.mem_of_getElem? e)) _ _ v) n

theorem solution : ∀ q ∈ rs, ∀ v, eval q v = zero := by
  have e : rs =
    [[ [.inl T], [.inr false], [.inr true,.inl T,.inl T] ],
     [ [.inl X], [.inr false], [.inr false,.inl X], [.inr true,.inl T,.inl T],
       [.inr true,.inl T,.inl T,.inl X] ],
     [ [.inr false],[.inr false] ], [ [.inr true],[.inr true] ]] := by decide
  rw [e]
  intro q h v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> funext n <;> cases n <;>
    simp [eval,applyStack,act,T,X,left,right,zero,sum,Bool.xor_assoc,Bool.xor_left_comm,
      Bool.xor_comm]

theorem no_ordinary_proof : ¬Modulo rs p [] := by
  rintro ⟨uses,h⟩
  let v : V := fun _ => true
  have e := h (fun s => applyStack s v 0)
  have ez : sum (combine rs uses) (fun s => applyStack s v 0) = false :=
    congrFun (annihilates uses v solution) 0
  rw [ez] at e
  exact Bool.noConfusion (show true = false from e)

theorem in_closure : ClosedIdeal rs p :=
  (checked_guard rs p plan verified).1.deep _ (checked_guard rs p plan verified).2

end Forest.Shift
#print axioms Forest.Shift.no_ordinary_proof
#print axioms Forest.Shift.in_closure
