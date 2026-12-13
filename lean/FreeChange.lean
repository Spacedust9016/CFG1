import Division
namespace Branch.Two
open Series
variable {A : Type}

def word (x : Bool → Series A) : List Bool → Series A
  | [] => E
  | i::t => cat (x i) (word x t)

def eval (x : Bool → Series A) (p : Poly Bool) : Series A :=
  fun w => sum p (fun s => word x s w)

def Free (x : Bool → Series A) :=
  ∀ p : Poly Bool, eval x p = Z → ∀ f, sum p f = false

theorem eval_cons (x : Bool → Series A) (s : List Bool) (p : Poly Bool) :
    eval x (s::p) = sx (word x s) (eval x p) := rfl

theorem eval_nil (x : Bool → Series A) : eval x [] = Z := rfl

theorem eval_append (x : Bool → Series A) (p q : Poly Bool) :
    eval x (p++q) = sx (eval x p) (eval x q) := by
  funext w; exact sum_append _ _ _

theorem word_append (x : Bool → Series A) (u v : List Bool) :
    word x (u++v) = cat (word x u) (word x v) := by
  induction u with
  | nil => exact (one_left _).symm
  | cons i u ih => rw [List.cons_append,word,word,ih,assoc]

theorem eval_mul (x : Bool → Series A) (p q : Poly Bool) :
    eval x (times p q) = cat (eval x p) (eval x q) := by
  have aux (s : List Bool) :
      eval x (q.map (s++·)) = cat (word x s) (eval x q) := by
    induction q with
    | nil => exact (cat_rzero _).symm
    | cons t q ih => rw [List.map_cons,eval_cons,eval_cons,word_append,ih,cat_right]
  induction p with
  | nil => exact (cat_zero _).symm
  | cons s p ih =>
    change eval x (q.map (s++·) ++ times p q) = _
    rw [eval_append,aux,ih,eval_cons,cat_left]

theorem eval_stack (x y : Bool → Series A) (R : Bool → Poly Bool)
    (h : ∀ i, eval y (R i) = x i) (s : List Bool) :
    eval y (stack R s) = word x s := by
  induction s with
  | nil => funext w; simp [stack,eval,word,sum]
  | cons i s ih => rw [stack,eval_mul,h,ih,word]

/-- The changed generator is Y X or Y X + Y. The other one stays Y.
Every expanded word has one longest summand, with a uniquely readable code. -/
def changeVar (i : Bool) (c : Bool) (j : Bool) : Poly Bool :=
  if j = i then [!i,i] :: (if c then [[!i]] else []) else [[!i]]

def encode (i : Bool) : List Bool → List Bool
  | [] => []
  | j::s => if j = i then (!i)::i::encode i s else (!i)::encode i s

theorem boundary (i : Bool) (s t : List Bool) : encode i s ≠ i :: t := by
  cases s with
  | nil => simp [encode]
  | cons j s => rw [encode];split <;> simp

theorem inject (i : Bool) (s t : List Bool) (h : encode i s = encode i t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons j t => rw [encode,encode] at h;split at h <;> contradiction
  | cons j s ih =>
    cases t with
    | nil => rw [encode,encode] at h;split at h <;> contradiction
    | cons k t =>
      rw [encode,encode] at h
      split at h <;> split at h
      · rename_i a b
        rw [a,b,ih t (List.cons.inj (List.cons.inj h).2).2]
      · exact False.elim (boundary i t _ (List.cons.inj h).2.symm)
      · exact False.elim (boundary i s _ (List.cons.inj h).2)
      · rename_i a b
        have : j = k := by cases j <;> cases k <;> cases i <;> simp_all
        rw [this,ih t (List.cons.inj h).2]

theorem longest (i c : Bool) (s : List Bool) :
    ∃ p, stack (changeVar i c) s = encode i s :: p ∧
      ∀ t ∈ p, t.length < (encode i s).length := by
  induction s with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons j s ih =>
    obtain ⟨p,h,k⟩ := ih
    rw [stack,h,encode]
    by_cases e : j = i
    · subst j
      cases c with
      | false =>
        simp only [changeVar,if_true,Bool.false_eq_true,if_false,times,List.flatMap_cons,
          List.flatMap_nil,List.append_nil,List.map_cons,List.cons_append,List.nil_append]
        refine ⟨_,rfl,?_⟩
        intro t ht;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        simp [k u hu]
      | true =>
        simp only [changeVar,if_true,times,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.map_cons,List.cons_append,List.nil_append]
        refine ⟨_,rfl,?_⟩
        intro t ht
        rcases List.mem_append.mp ht with h|h
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h;simp [k u hu]
        · rcases List.mem_cons.mp h with rfl|h
          · simp
          · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h;have := k u hu;simp;omega
    · simp only [changeVar,if_neg e,times,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.map_cons,List.cons_append,List.nil_append]
      refine ⟨_,rfl,?_⟩
      intro t ht;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht;simp [k u hu]

theorem bit (i c : Bool) (s t : List Bool)
    (h : (encode i t).length ≤ (encode i s).length) :
    sum (stack (changeVar i c) t) (fun v => decide (encode i s = v)) = decide (s = t) := by
  obtain ⟨q,e,lt⟩ := longest i c t
  have none : sum q (fun v => decide (encode i s = v)) = false := by
    refine (sum_congr _ _ (fun _ => false) ?_).trans (sum_zero _ _ (by simp))
    intro v hv;apply decide_eq_false
    intro he;subst v
    have := lt _ hv;omega
  rw [e,sum,none,Bool.xor_false]
  exact decide_eq_decide.mpr ⟨inject i s t,congrArg _⟩

theorem lift_free (x y : Bool → Series A) (i c : Bool) (hy : Free y)
    (h : ∀ j, eval y (changeVar i c j) = x j) : Free x := by
  intro p hp f
  let q := norm p
  have e : eval y (subst (changeVar i c) q) = Z := by
    funext w
    unfold eval subst
    rw [sum_bind]
    change sum q (fun s => eval y (stack (changeVar i c) s) w) = _
    simp only [eval_stack x y _ h,q,norm_sum]
    exact congrFun hp w
  have empty : q = [] := by
    apply Classical.byContradiction;intro ne
    obtain ⟨n,bnd⟩ := Expose.bound q (fun s => (encode i s).length)
    have ex : ∃ s, s ∈ q := by
      cases eq : q with
      | nil => contradiction
      | cons t u => exact ⟨t,by simp⟩
    obtain ⟨s,hs,m⟩ := Leading.minimum (fun s => s ∈ q)
      (fun t => n - (encode i t).length) ex
    have z := hy _ e (fun v => decide (encode i s = v))
    unfold subst at z
    rw [sum_bind,sum_congr _ _ (fun t => decide (s = t)) (by
      intro t ht;apply bit;have := m t ht;have := bnd s hs;omega),
      unique_bit _ _ (norm_nodup p) hs] at z
    contradiction
  rw [← norm_sum,show norm p = [] from empty];rfl
end Branch.Two
#print axioms Branch.Two.lift_free
