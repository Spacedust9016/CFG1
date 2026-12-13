import Guard

/-! A tree T is a leaf b or a fork aTT. X generates a nonempty
sequence of trees. In X T = T X both starts parse uniquely. The
certificate makes just one recursive call, guarded only on the right. -/
namespace Forest
open Branch Branch.Adic

abbrev T := false
abbrev X := true
def G : Grammar Bool Bool
  | false, false => [[]]
  | false, true => [[T,T]]
  | true, false => [[],[X]]
  | true, true => [[T,T],[T,T,X]]

def score : List Bool → Int
  | [] => 0
  | false::w => score w + 1
  | true::w => score w - 1

def trees (k : Nat) := List.replicate k T
def forest (k j : Nat) := trees k ++ X :: trees j

theorem cons_tree (k : Nat) : trees (k+1) = T :: trees k := List.replicate_succ

theorem exact_count (w : List Bool) (k : Nat) :
    count G (trees k) w ≤ 1 ∧ (count G (trees k) w > 0 → score w = k) := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => simp [trees,count,score]
    | succ k => simp [cons_tree,count]
  | cons a w ih =>
    cases k with
    | zero => simp [trees,count,step]
    | succ k =>
      rw [cons_tree,count,step]
      cases a with
      | false =>
        simp only [G,List.map_cons,List.map_nil,List.nil_append,List.sum_cons,List.sum_nil,
          Nat.add_zero,score]
        have := ih k
        omega
      | true =>
        simp only [G,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.sum_cons,
          List.sum_nil,Nat.add_zero,score]
        have h := ih (k+2)
        rw [cons_tree,cons_tree] at h
        omega

theorem forest_bound (w : List Bool) (k j : Nat) :
    count G (forest k j) w ≤ 1 ∧ (count G (forest k j) w > 0 → score w > (k : Int) + j) := by
  induction w generalizing k with
  | nil =>
    cases k <;> simp [forest,trees,List.replicate_succ,count]
  | cons a w ih =>
    cases k with
    | zero =>
      change count G (X :: trees j) (a::w) ≤ 1 ∧
        (count G (X :: trees j) (a::w) > 0 → score (a::w) > (0 : Int) + j)
      cases a with
      | false =>
        simp only [count,step,G,X,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
          List.sum_cons,List.sum_nil,Nat.add_zero,score]
        have h := ih 0
        have u := exact_count w j
        change count G (true :: trees j) w ≤ 1 ∧
          (count G (true :: trees j) w > 0 → score w > (0 : Int) + j) at h
        omega
      | true =>
        simp only [count,step,G,X,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
          List.sum_cons,List.sum_nil,Nat.add_zero,score]
        have h := ih 2
        have u := exact_count w (j+2)
        rw [cons_tree,cons_tree] at u
        change count G (T :: T :: true :: trees j) w ≤ 1 ∧
          (count G (T :: T :: true :: trees j) w > 0 → score w > (2 : Int) + j) at h
        omega
    | succ k =>
      have f (l : Nat) : forest (l+1) j = T :: forest l j := by rw [forest,cons_tree];rfl
      rw [f]
      cases a with
      | false =>
        simp only [count,step,G,T,List.map_cons,List.map_nil,List.nil_append,List.sum_cons,
          List.sum_nil,Nat.add_zero,score]
        have := ih k
        omega
      | true =>
        simp only [count,step,G,T,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
          List.sum_cons,List.sum_nil,Nat.add_zero,score]
        have h := ih (k+2)
        rw [f,f] at h
        unfold T at h
        omega

def both := [false,true]
def u : Bool ⊕ Bool := .inl X
def p : Poly (Bool ⊕ Bool) := [embed [X,T],embed [T,X]]

/- With R = X + T + TX, the identity is P = XR + RX + PX.
   The original equation rows give R = E_X + E_T + E_T X. -/
def facts : List (Use (Bool ⊕ Bool)) :=
  [⟨[u],1,[]⟩,⟨[u],0,[]⟩,⟨[u],0,[u]⟩,⟨[],1,[u]⟩,⟨[],0,[u]⟩,⟨[],0,[u,u]⟩]
def plan : List (Plan (Bool ⊕ Bool)) := [⟨p,facts,[⟨[],0,[u]⟩]⟩]
def rs := equations G both both

theorem verified : checkGuard rs p plan = true := by decide
theorem no_call_fails : checkGuard rs p [⟨p,facts,[]⟩] = false := by decide
theorem circular_fails : checkGuard rs p [⟨p,[],[⟨[],0,[]⟩]⟩] = false := by decide

theorem equal : ∀ w, Language G [X,T] w ↔ Language G [T,X] w :=
  guarded_equivalence G both (by decide) (by decide) both (by decide)
    [X,T] [T,X] (fun w => (forest_bound w 0 1).1) (fun w => (forest_bound w 1 0).1)
    plan verified
end Forest
#print axioms Forest.equal
