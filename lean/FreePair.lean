import FreeChange
/-! Cohn's two-generator argument over GF(2). We need independence
only for finite polynomials. The induction parameter is the length of
any word detecting noncommutation. No assumption on the alphabet. -/
namespace Branch.Two
open Series
variable {A : Type}

def cut (i : Bool) (p : Poly Bool) : Poly Bool :=
  p.filterMap (fun s => match s with
    | [] => none
    | j::t => if j = i then some t else none)

theorem split_sum (i : Bool) (p : Poly Bool) (f : List Bool → Bool) :
    sum p f = ((nullable p && f []) ^^
      (sum (cut i p) (fun t => f (i::t)) ^^ sum (cut (!i) p) (fun t => f ((!i)::t)))) := by
  have cc (x y : Bool) (t : List Bool) (q : Poly Bool) :
      cut x ((y::t)::q) = if y = x then t :: cut x q else cut x q := by
    by_cases h : y = x <;> simp [cut,List.filterMap_cons,h]
  have nn (x : Bool) (q : Poly Bool) : cut x ([]::q) = cut x q := rfl
  unfold nullable
  induction p with
  | nil => rfl
  | cons s p ih =>
    rw [sum,ih,sum]
    cases s with
    | nil =>
      rw [nn,nn]
      cases sum p List.isEmpty <;> simp
    | cons j s =>
      rw [cc,cc]
      cases i <;> cases j <;> simp [sum,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem cat_eval (x : Bool → Series A) (i : Bool) (p : Poly Bool) (w : List A) :
    cat (x i) (eval x p) w = sum p (fun s => word x (i::s) w) := by
  induction p with
  | nil => exact congrFun (cat_rzero _) w
  | cons s p ih => rw [eval_cons,cat_right,sx,sum,word,ih]

theorem cut_short (i : Bool) (p : Poly Bool) (n : Nat) (h : ∀ s ∈ p, s.length < n+1) :
    ∀ t ∈ cut i p, t.length < n := by
  intro t ht
  obtain ⟨s,hs,e⟩ := List.mem_filterMap.mp ht
  cases s with
  | nil => contradiction
  | cons j s =>
    change (if j = i then some s else none) = some t at e
    split at e
    · cases e;simpa using h _ hs
    · contradiction

theorem from_independent (x : Bool → Series A) (i : Bool) (proper : ∀ j, x j [] = false)
    (live : Live (x (!i)))
    (indep : ∀ f g, cat (x i) f = cat (x (!i)) g → ¬Live f) : Free x := by
  intro p h
  obtain ⟨n,hn⟩ := Expose.bound p List.length
  induction n generalizing p with
  | zero =>
    intro f;apply Eq.trans _ (sum_zero p (fun _ => false) (by simp))
    apply sum_congr;intro s hs;have := hn s hs;omega
  | succ n ih =>
    have coeff (w : List A) := congrFun h w
    have eq (w : List A) : ((nullable p && E w) ^^
        (cat (x i) (eval x (cut i p)) w ^^ cat (x (!i)) (eval x (cut (!i) p)) w)) = false := by
      rw [cat_eval,cat_eval]
      exact (split_sum i p (fun s => word x s w)).symm.trans (coeff w)
    have eps : nullable p = false := by
      have e := eq [];simpa [E,cat,proper] using e
    have rel : cat (x i) (eval x (cut i p)) = cat (x (!i)) (eval x (cut (!i) p)) := by
      funext w
      have e := eq w
      rw [eps,Bool.false_and,Bool.false_xor] at e
      exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e
    have a := dead (indep _ _ rel)
    have b : eval x (cut (!i) p) = Z := by
      apply cancelL live
      rw [← rel,a];unfold Z;rw [cat_rzero,cat_rzero]
    intro f
    rw [split_sum i,eps,ih _ a (cut_short _ _ _ hn),ih _ b (cut_short _ _ _ hn)];rfl

def dropE (z : Series A) := if z [] then sx z E else z

theorem drop_zero (z : Series A) : dropE z [] = false := by
  unfold dropE;cases h : z [] <;> simp [sx,h,E]

theorem drop_comm (z y : Series A) :
    sx (cat (dropE z) y) (cat y (dropE z)) = sx (cat z y) (cat y z) := by
  unfold dropE;split
  · funext w
    simp [cat_left,cat_right,one_left,one_right,sx,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  · rfl

def smaller (x : Bool → Series A) (i : Bool) (z : Series A) (j : Bool) :=
  if j = i then dropE z else x (!i)

theorem recover (x : Bool → Series A) (i : Bool) (z : Series A)
    (e : x i = cat (x (!i)) z) (j : Bool) :
    eval (smaller x i z) (changeVar i (z []) j) = x j := by
  by_cases v : j = i
  · subst j
    cases hz : z [] with
    | false =>
      funext w
      simp [changeVar,eval,word,smaller,one_right,dropE,hz,sum]
      exact congrFun e.symm w
    | true =>
      funext w
      simp [changeVar,eval,word,smaller,one_right,dropE,hz,sum,cat_right,sx]
      exact congrFun e.symm w
  · have h : j = !i := by cases j <;> cases i <;> simp_all
    subst j;funext w;simp [changeVar,eval,word,smaller,one_right,sum]

def Clash (x : Bool → Series A) (w : List A) :=
  cat (x false) (x true) w ≠ cat (x true) (x false) w

theorem clash_iff (x : Bool → Series A) (w : List A) (i : Bool) :
    Clash x w ↔ sx (cat (x i) (x (!i))) (cat (x (!i)) (x i)) w = true := by
  unfold Clash sx
  cases i <;> simp only [Bool.not_false,Bool.not_true] <;>
    cases cat (x false) (x true) w <;> cases cat (x true) (x false) w <;> decide

theorem reduce_clash (x : Bool → Series A) (i : Bool) (z : Series A) (w : List A)
    (proper : ∀ j, x j [] = false) (e : x i = cat (x (!i)) z) (h : Clash x w) :
    ∃ v : List A, v.length < w.length ∧ Clash (smaller x i z) v := by
  have d := (clash_iff x w i).mp h
  rw [e,assoc,← cat_right] at d
  obtain ⟨v,hv,k⟩ := shorter d (proper _)
  refine ⟨v,hv,(clash_iff _ _ i).mpr ?_⟩
  simp [smaller,drop_comm,k]

theorem live_of_clash (x : Bool → Series A) (w : List A) (h : Clash x w) (i : Bool) :
    Live (x i) := by
  apply Classical.byContradiction;intro no
  have t := (clash_iff x w i).mp h
  rw [dead no] at t
  unfold Z at t
  simp [cat_zero,cat_rzero,sx] at t

theorem free_of_clash (x : Bool → Series A) (proper : ∀ j, x j [] = false)
    (w : List A) (h : Clash x w) : Free x := by
  classical
  suffices go : ∀ n, ∀ y : Bool → Series A, (∀ j, y j [] = false) →
      ∀ v : List A, v.length = n → Clash y v → Free y from go _ x proper w rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y pos v len bad
    have live := live_of_clash y v bad
    obtain ⟨a,ha⟩ := first (live false)
    obtain ⟨b,hb⟩ := first (live true)
    have goDir (i : Bool) (u t : List A)
        (hu : FirstAt (y i) u) (ht : FirstAt (y (!i)) t) (le : t.length ≤ u.length) :
        Free y := by
      by_cases dep : ∃ f g, cat (y i) f = cat (y (!i)) g ∧ Live f
      · obtain ⟨f,g,eq,hf⟩ := dep
        obtain ⟨z,hz⟩ := divide hu ht le hf eq
        obtain ⟨r,lt,cl⟩ := reduce_clash y i z v pos hz bad
        have hpos : ∀ j, smaller y i z j [] = false := by
          intro j;unfold smaller;split
          · exact drop_zero z
          · exact pos _
        exact lift_free y _ i _ (ih _ (by show r.length < n;omega) _ hpos r rfl cl)
          (recover y i z hz)
      · exact from_independent y i pos (live _) (fun f g e h => dep ⟨f,g,e,h⟩)
    rcases Nat.le_total a.length b.length with le|le
    · exact goDir true b a hb ha le
    · exact goDir false a b ha hb le
end Branch.Two
#print axioms Branch.Two.free_of_clash
