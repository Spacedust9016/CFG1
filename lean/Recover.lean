import Branch

/-! Recover a source grammar's variables from its start, then replay
    those expressions on an unrelated, possibly branching grammar. -/
namespace Branch
variable {A I J : Type}

abbrev Series (A : Type) := List A → Bool
def sx (x y : Series A) : Series A := fun w => x w ^^ y w
def dx (a : A) (x : Series A) : Series A := fun w => x (a::w)
def cat (x y : Series A) : Series A
  | [] => x [] && y []
  | a::w => (x [] && y (a::w)) ^^ cat (dx a x) y w

def sem (G : Grammar I A) (p : Poly I) : Series A :=
  fun w => sum p (fun s => run G s w)
def lit (G : Grammar I A) (s : List I) : Series A := run G s

theorem cat_left (x y z : Series A) : cat (sx x y) z = sx (cat x z) (cat y z) := by
  funext w
  induction w generalizing x y with
  | nil => simp only [cat,sx]; cases x [] <;> cases y [] <;> cases z [] <;> decide
  | cons a w ih =>
    have h : dx a (sx x y) = sx (dx a x) (dx a y) := rfl
    simp only [sx,cat,h,ih]

    cases z (a::w) <;> simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem cat_right (x y z : Series A) : cat x (sx y z) = sx (cat x y) (cat x z) := by
  funext w
  induction w generalizing x with
  | nil => simp only [cat,sx]; cases x [] <;> cases y [] <;> cases z [] <;> decide
  | cons a w ih =>
    simp only [sx,cat,ih]
    cases x [] <;> simp [sx,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem cat_zero (x : Series A) : cat (fun _ => false) x = (fun _ => false) := by
  funext w
  induction w with
  | nil => rfl
  | cons a w ih => rw [cat,Bool.false_and,Bool.false_xor];exact ih

theorem cat_rzero (x : Series A) : cat x (fun _ => false) = (fun _ => false) := by
  funext w
  induction w generalizing x with
  | nil => simp [cat]
  | cons a w ih => simp [cat,ih]

theorem sem_single (G : Grammar I A) (s : List I) : sem G [s] = lit G s := by
  funext w; simp [sem,lit,sum]

theorem sem_add (G : Grammar I A) (p q : Poly I) :
    sem G (p ++ q) = sx (sem G p) (sem G q) := by
  funext w;exact sum_append _ _ _

theorem sem_cons (G : Grammar I A) (s : List I) (p : Poly I) :
    sem G (s::p) = sx (lit G s) (sem G p) := rfl

theorem sem_deriv (G : Grammar I A) (p : Poly I) (a : A) :
    sem G (deriv G a p) = dx a (sem G p) := by
  funext w;exact sum_bind _ _ _

theorem lit_step (G : Grammar I A) (s : List I) (a : A) :
    dx a (lit G s) = sem G (step G a s) := rfl

theorem cat_sum (G : Grammar I A) (p : Poly I) (y : Series A) (w : List A) :
    cat (sem G p) y w = sum p (fun s => cat (lit G s) y w) := by
  induction p with
  | nil => exact congrFun (cat_zero y) w
  | cons s p ih => rw [sem_cons,cat_left,sx,sum,ih]

theorem lit_cat (G : Grammar I A) (l r : List I) :
    lit G (l ++ r) = cat (lit G l) (lit G r) := by
  funext w
  induction w generalizing l with
  | nil => cases l <;> rfl
  | cons a w ih =>
    rw [cat,lit_step,cat_sum]
    cases l with
    | nil => simp [lit,step,sum,run]
    | cons i l =>
      simp only [List.cons_append,step,sum_map]
      have hz : lit G (i::l) [] = false := rfl
      rw [hz,Bool.false_and,Bool.false_xor]
      change sum ((G i a).map (· ++ (l ++ r))) (fun t => run G t w) = _
      rw [sum_map]
      simp only [← ih,List.append_assoc]; rfl

def times (p q : Poly I) : Poly I := p.flatMap fun s => q.map (s ++ ·)

theorem sem_times (G : Grammar I A) (p q : Poly I) :
    sem G (times p q) = cat (sem G p) (sem G q) := by
  induction p with
  | nil => exact (cat_zero (sem G q)).symm
  | cons s p ih =>
    change sem G (q.map (s ++ ·) ++ times p q) = _
    rw [sem_add,ih,sem_cons,cat_left]
    suffices sem G (q.map (s ++ ·)) = cat (lit G s) (sem G q) by rw [this]
    clear ih
    induction q with
    | nil => exact (cat_rzero (lit G s)).symm
    | cons t q ih =>
      rw [List.map_cons,sem_cons,sem_cons,cat_right,lit_cat,ih]

def stack (R : I → Poly J) : List I → Poly J
  | [] => [[]]
  | i::s => times (R i) (stack R s)
def subst (R : I → Poly J) (p : Poly I) := p.flatMap (stack R)

theorem sem_stack (H : Grammar J A) (R : I → Poly J) (i : I) (s : List I) :
    sem H (stack R (i::s)) = cat (sem H (R i)) (sem H (stack R s)) :=
  sem_times _ _ _

theorem sem_sub (H : Grammar J A) (R : I → Poly J) (p : Poly I) (w : List A) :
    sem H (subst R p) w = sum p (fun s => sem H (stack R s) w) := sum_bind _ _ _

theorem subst_append (H : Grammar J A) (R : I → Poly J) (p : Poly I) (s : List I) :
    sem H (subst R (p.map (· ++ s))) = cat (sem H (subst R p)) (sem H (stack R s)) := by
  have assoc (p q r : Poly J) : times (times p q) r = times p (times q r) := by
    simp [times,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  have st (l : List I) : stack R (l ++ s) = times (stack R l) (stack R s) := by
    induction l with
    | nil => simp [stack,times]
    | cons i l ih => rw [List.cons_append,stack,stack,ih,assoc]
  rw [← sem_times]
  congr 1
  simp only [subst,List.flatMap_map,times,List.flatMap_assoc,st]

/-- Substitution is exact if the images have the correct root bits
    and the correct derivative for each letter. The recursive calls may
    branch into arbitrarily long lists of other unknowns. -/
theorem reconstruction (G : Grammar I A) (H : Grammar J A) (R : I → Poly J)
    (h0 : ∀ i, sem H (R i) [] = false)
    (rules : ∀ i a, dx a (sem H (R i)) = sem H (subst R (G i a))) :
    ∀ s, sem H (stack R s) = lit G s := by
  intro s
  funext w
  induction w generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons i s => rw [sem_stack,cat,h0];rfl
  | cons a w ih =>
    cases s with
    | nil => rw [stack,sem_single];rfl
    | cons i s =>
      rw [sem_stack,cat,h0,Bool.false_and,Bool.false_xor,rules,← subst_append,sem_sub]
      simp only [ih,lit,run,step]

inductive Expr (A : Type)
  | start
  | eps
  | plus (f g : Expr A)
  | seq (f g : Expr A)
  | take (a : A) (f : Expr A)
  deriving Repr

def play (G : Grammar I A) (s : List I) : Expr A → Poly I
  | .start => [s]
  | .eps => [[]]
  | .plus f g => play G s f ++ play G s g
  | .seq f g => times (play G s f) (play G s g)
  | .take a f => deriv G a (play G s f)

theorem replay (G : Grammar I A) (s : List I) (H : Grammar J A) (t : List J)
    (e : lit G s = lit H t) (f : Expr A) :
    sem G (play G s f) = sem H (play H t f) := by
  induction f with
  | start => simpa [play,sem_single] using e
  | eps =>
    rw [play,play,sem_single,sem_single];funext w
    cases w <;> rfl
  | plus f g hf hg => rw [play,play,sem_add,sem_add,hf,hg]
  | seq f g hf hg => rw [play,play,sem_times,sem_times,hf,hg]
  | take a f h => rw [play,play,sem_deriv,sem_deriv,h]

theorem givenImages (G : Grammar I A) (H : Grammar J A) (R : I → Poly J)
    (images : ∀ i, sem H (R i) = lit G [i]) :
    ∀ s, sem H (stack R s) = lit G s := by
  intro s
  induction s with
  | nil =>
    rw [stack,sem_single];funext w
    cases w <;> rfl
  | cons i s ih =>
    rw [sem_stack,images,ih,← lit_cat];rfl

def Recover (G : Grammar I A) (s : List I) (access : I → Expr A) :=
  ∀ i, sem G (play G s (access i)) = lit G [i]

def Checks (G : Grammar I A) (s : List I) (H : Grammar J A) (t : List J) (R : I → Poly J) :=
  sem H (stack R s) = lit H t ∧
  (∀ i, sem H (R i) [] = false) ∧
  (∀ i a, sem H (deriv H a (R i)) = sem H (subst R (G i a)))

/-- The forward direction rules out spurious failures caused by choosing
    the wrong translation. It is here that recovery from the start matters. -/
theorem criterion (G : Grammar I A) (s : List I) (H : Grammar J A) (t : List J)
    (access : I → Expr A) (ha : Recover G s access) :
    lit G s = lit H t ↔ Checks G s H t (fun i => play H t (access i)) := by
  let R := fun i => play H t (access i)
  constructor
  · intro e
    have im (i : I) : sem H (R i) = lit G [i] :=
      (replay G s H t e (access i)).symm.trans (ha i)
    have tr := givenImages G H R im
    change Checks G s H t R
    refine ⟨(tr s).trans e,fun i => by rw [im];rfl,?_⟩
    intro i a
    rw [sem_deriv,im,lit_step]
    funext w
    rw [sem_sub]
    simp only [tr]
    simp [step,sem,lit]
  · rintro ⟨root,h0,rules⟩
    have ok := reconstruction G H R h0 (fun i a => (sem_deriv H (R i) a).symm.trans (rules i a))
    exact (ok s).symm.trans root

def Faithful (H : Grammar J A) := ∀ p q, sem H p = sem H q →
  ∀ f : List J → Bool, sum p f = sum q f

variable [DecidableEq I] [DecidableEq J]

def recoverOK (G : Grammar I A) (s : List I) (source : List I) (access : I → Expr A) :=
  source.all (fun i => matchPoly (play G s (access i)) [[i]])

theorem rec_ok (G : Grammar I A) (s : List I) (source : List I) (full : ∀ i, i ∈ source)
    (access : I → Expr A) (h : recoverOK G s source access = true) : Recover G s access := by
  intro i
  rw [← sem_single]
  funext w;exact matching ((List.all_eq_true.mp h) i (full i)) _

/-- Test syntactic equality modulo pair cancellation. Only the stacks
    that actually appear in the two polynomials need be probed. -/
def samePoly (p q : Poly I) :=
  (p ++ q).all fun s => !(sum (p ++ q) (fun t => decide (s = t)))

theorem sum_from_bits (p : Poly I)
    (h : ∀ s ∈ p, sum p (fun t => decide (s = t)) = false) (f : List I → Bool) :
    sum p f = false := by
  classical
  let bits := fun s t : List I => decide (s = t)
  have aux (l : Poly I) (g : List I → Bool) (support : ∀ s ∈ p, g s = true → s ∈ l) :
      sum p g = false := by
    induction l generalizing g with
    | nil =>
      have zz (u : Poly I) (hh : ∀ s ∈ u, g s = false) : sum u g = false := by
        induction u with
        | nil => rfl
        | cons t u ih => rw [sum,hh t (by simp),ih (by simp_all)];rfl
      exact zz _ (fun s hs => Bool.eq_false_iff.mpr (by intro e;simpa using support s hs e))
    | cons x l ih =>
      by_cases hx : x ∈ p ∧ g x = true
      · have hnew := ih (fun s => g s ^^ bits x s) (by
          intro s hs e
          by_cases ex : x = s
          · subst s; simp [bits,hx.2] at e
          · simp [bits,ex] at e
            exact (List.mem_cons.mp (support s hs e)).resolve_left (Ne.symm ex))
        rw [sum_xor,h x hx.1,Bool.xor_false] at hnew
        exact hnew
      · apply ih g;intro s hs e
        rcases List.mem_cons.mp (support s hs e) with rfl|hm
        · exact False.elim (hx ⟨hs,e⟩)
        · exact hm
  exact aux p f (fun _ hs _ => hs)

theorem samePoly_sound {p q : Poly J} (h : samePoly p q = true) (f : List J → Bool) :
    sum p f = sum q f := by
  simp only [samePoly,List.all_eq_true,Bool.not_eq_true'] at h
  have e := sum_from_bits (p ++ q) h f
  rw [sum_append] at e
  cases hp : sum p f <;> cases hq : sum q f <;> simp_all

omit [DecidableEq I] in
theorem samePoly_iff (H : Grammar J A) (hf : Faithful H) (p q : Poly J) :
    samePoly p q = true ↔ sem H p = sem H q := by
  constructor
  · intro h;funext w;exact samePoly_sound h _
  · intro e
    simp only [samePoly,List.all_eq_true,Bool.not_eq_true']
    intro s _
    rw [sum_append,hf p q e,Bool.xor_self]

def compare (G : Grammar I A) (s : List I) (H : Grammar J A) (t : List J)
    (source : List I) (abc : List A) (access : I → Expr A) : Bool :=
  let R := fun i => play H t (access i)
  samePoly (stack R s) [t] &&
  (source.all fun i => !nullable (R i)) &&
  (source.all fun i => abc.all fun a =>
    samePoly (deriv H a (R i)) (subst R (G i a)))

omit [DecidableEq I] in
theorem compare_correct (G : Grammar I A) (s : List I) (H : Grammar J A) (t : List J)
    (source : List I) (full : ∀ i, i ∈ source) (abc : List A) (all : ∀ a, a ∈ abc)
    (access : I → Expr A) (ha : Recover G s access) (hf : Faithful H)
    (hs : Unique G s) (ht : Unique H t) :
    compare G s H t source abc access = true ↔ (∀ w, Language G s w ↔ Language H t w) := by
  have e : lit G s = lit H t ↔ (∀ w, Language G s w ↔ Language H t w) := by
    simp only [funext_iff,lit,← run_iff G s hs,← run_iff H t ht]
    apply forall_congr';intro w;cases run G s w <;> cases run H t w <;> decide
  rw [← e,criterion G s H t access ha]
  simp only [compare,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    samePoly_iff H hf,sem_single,Checks]
  exact ⟨fun ⟨⟨h,b⟩,d⟩ => ⟨h,fun i => b i (full i),fun i a => d i (full i) a (all a)⟩,
    fun ⟨h,b,d⟩ => ⟨⟨h,fun i _ => b i⟩,fun i _ a _ => d i a⟩⟩

end Branch
#print axioms Branch.compare_correct
