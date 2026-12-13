import Std

/-! Parity certificates for arbitrary, mutually recursive branching.
    A rule X → a Y₁ ... Yₖ consumes one letter and pushes a list.
    No bound on k or on the stack is used in the soundness proof. -/
namespace Branch
variable {A N X Y : Type}
abbrev Poly (N : Type) := List (List N)
abbrev Grammar (N A : Type) := N → A → Poly N

def sum (v : List X) (f : X → Bool) : Bool :=
  match v with
  | [] => false
  | h::t => f h ^^ sum t f

theorem sum_append (v w : List X) (f : X → Bool) :
    sum (v ++ w) f = (sum v f ^^ sum w f) := by
  induction v <;> simp_all [sum,Bool.xor_assoc]

theorem sum_map (v : List X) (f : X → Y) (g : Y → Bool) :
    sum (v.map f) g = sum v (fun x => g (f x)) := by
  induction v <;> simp_all [sum]

theorem sum_bind (v : List X) (f : X → List Y) (g : Y → Bool) :
    sum (v.flatMap f) g = sum v (fun x => sum (f x) g) := by
  induction v <;> simp_all [sum,sum_append]

theorem sum_zero (v : List X) (f : X → Bool) (h : ∀ x, f x = false) :
    sum v f = false := by induction v <;> simp_all [sum]

theorem sum_xor (v : List X) (f g : X → Bool) :
    sum v (fun x => f x ^^ g x) = (sum v f ^^ sum v g) := by
  induction v with
  | nil => rfl
  | cons h v ih =>
    simp only [sum,ih]
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem swap_sum (v : List X) (w : List Y) (f : X → Y → Bool) :
    sum v (fun x => sum w (f x)) = sum w (fun y => sum v (fun x => f x y)) := by
  induction v with
  | nil => simp [sum,sum_zero]
  | cons h v ih =>
    simp only [sum,ih]
    exact (sum_xor w _ _).symm

def step (G : Grammar N A) (a : A) : List N → Poly N
  | [] => []
  | i::r => (G i a).map (· ++ r)

def deriv (G : Grammar N A) (a : A) (p : Poly N) := p.flatMap (step G a)

def run (G : Grammar N A) (s : List N) : List A → Bool
  | [] => s.isEmpty
  | a::w => sum (step G a s) (fun t => run G t w)

def count (G : Grammar N A) (s : List N) : List A → Nat
  | [] => if s.isEmpty then 1 else 0
  | a::w => ((step G a s).map (fun t => count G t w)).sum

def Language (G : Grammar N A) (s : List N) (w : List A) := 0 < count G s w
def Unique (G : Grammar N A) (s : List N) := ∀ w, count G s w ≤ 1

theorem parity_sum (v : List X) (f : X → Nat) :
    sum v (fun x => decide (f x % 2 = 1)) = decide ((v.map f).sum % 2 = 1) := by
  induction v with
  | nil => rfl
  | cons h v ih =>
    rw [sum,ih,List.map_cons,List.sum_cons]
    by_cases a : f h % 2 = 1 <;> by_cases b : (v.map f).sum % 2 = 1 <;>
      simp [a,b] <;> omega

theorem run_parity (G : Grammar N A) (w : List A) (s : List N) :
    run G s w = decide (count G s w % 2 = 1) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons a w ih =>
    rw [run,count]
    simp only [ih]
    exact parity_sum _ _

theorem run_iff (G : Grammar N A) (s : List N) (h : Unique G s) (w : List A) :
    run G s w = true ↔ Language G s w := by
  rw [run_parity,decide_eq_true_eq,Language]
  have := h w
  omega

/-- An identity p is interpreted with any possible unfinished suffix r. -/
def Eval (G : Grammar N A) (p : Poly N) (r : List N) (w : List A) :=
  sum p (fun s => run G (s ++ r) w)

def nullable (p : Poly N) := sum p List.isEmpty

theorem eval_nil (G : Grammar N A) (p : Poly N) (r : List N) :
    Eval G p r [] = (nullable p && r.isEmpty) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold Eval nullable at *
    cases t <;> cases r <;> simp_all [sum,run]

/-- A derivative that meets an empty stack must continue in r.
    The extra term cancels for each certified identity. -/
theorem eval_cons (G : Grammar N A) (p : Poly N) (r : List N) (a : A) (w : List A) :
    Eval G p r (a::w) = (Eval G (deriv G a p) r w ^^ (nullable p && run G r (a::w))) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold Eval nullable at *
    simp only [sum,deriv,List.flatMap_cons,sum_append] at *
    rw [ih]
    cases t with
    | nil =>
      simp only [List.nil_append,step,sum,List.isEmpty_nil]
      cases sum p List.isEmpty <;> cases run G r (a::w) <;>
        simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    | cons i t =>
      simp only [List.cons_append,run,step,sum_map,List.append_assoc]
      simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

def inside (l : List N) (p : Poly N) (r : List N) : Poly N :=
  p.map (fun s => l ++ s ++ r)

/-- Left contexts may consume arbitrarily many letters or grow new branches.
    The induction measure is the remaining input length. -/
theorem context (G : Grammar N A) (p : Poly N) (w : List A)
    (h : ∀ u : List A, u.length ≤ w.length → ∀ r, Eval G p r u = false)
    (l r : List N) : sum p (fun s => run G (l ++ s ++ r) w) = false := by
  induction w generalizing l with
  | nil =>
    cases l with
    | nil => exact h [] (by simp) r
    | cons i l => exact sum_zero _ _ (by intro s;rfl)
  | cons a w ih =>
    cases l with
    | nil => exact h _ (Nat.le_refl _) r
    | cons i l =>
      simp only [List.cons_append,run,step,sum_map,List.append_assoc]
      rw [swap_sum]
      apply sum_zero
      intro t
      have small (u : List A) (e : u.length ≤ w.length) := h u (by simp;omega)
      simpa only [List.append_assoc] using ih small (t ++ l)

/-- A finite certificate lists generators and a context expansion for
    each letter derivative. Index zero is the queried identity. -/
structure Use (N : Type) where
  before : List N
  index : Nat
  after : List N
  deriving Repr

def combine (rows : List (Poly N)) (uses : List (Use N)) :=
  uses.flatMap fun t => inside t.before (rows[t.index]?.getD []) t.after

theorem combine_ok (G : Grammar N A) (rows : List (Poly N)) (uses : List (Use N))
    (v : List A)
    (h : ∀ p ∈ rows, ∀ u : List A, u.length ≤ v.length → ∀ r, Eval G p r u = false)
    (r : List N) : Eval G (combine rows uses) r v = false := by
  unfold Eval combine
  rw [sum_bind];apply sum_zero
  intro t
  unfold inside;rw [sum_map]
  cases e : rows[t.index]? with
  | none => rfl
  | some p =>
    have hp := List.mem_of_getElem? e
    simpa only [Option.getD_some,List.append_assoc] using
      context G p v (h p hp) t.before (t.after ++ r)

variable [DecidableEq N]

def toggle (x : List N) (s : Poly N) : Poly N :=
  if x ∈ s then s.erase x else x :: s

def norm (p : Poly N) := p.foldr toggle []

theorem erase_sum (x : List N) (s : Poly N) (h : x ∈ s) (f : List N → Bool) :
    sum s f = (f x ^^ sum (s.erase x) f) := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    by_cases e : y = x
    · subst y; simp [sum]
    · have hm := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [List.erase_cons_tail (by simpa using e),sum,sum,ih hm,Bool.xor_left_comm]

theorem norm_sum (p : Poly N) (f : List N → Bool) :
    sum (norm p) f = sum p f := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change sum (toggle x (norm p)) f = (f x ^^ sum p f)
    rw [← ih]
    by_cases e : x ∈ norm p
    · rw [toggle,if_pos e,erase_sum x _ e,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    · rw [toggle,if_neg e];rfl

def matchPoly (p q : Poly N) := (norm (p ++ q)).isEmpty

theorem matching {p q : Poly N} (e : matchPoly p q = true) (f : List N → Bool) :
    sum p f = sum q f := by
  have h := norm_sum (p ++ q) f
  rw [List.isEmpty_iff.mp e,sum_append] at h
  change false = (_ ^^ _) at h
  cases hp : sum p f <;> cases hq : sum q f <;> simp_all

structure Certificate (N A : Type) where
  rows : List (Poly N)
  plan : Nat → A → List (Use N)

def check (G : Grammar N A) (alphabet : List A) (s t : List N) (c : Certificate N A) :=
  c.rows.head? == some [s,t] &&
    c.rows.all (fun p => !nullable p) &&
    (List.range c.rows.length).all (fun i => alphabet.all (fun a =>
      matchPoly (deriv G a (c.rows[i]?.getD [])) (combine c.rows (c.plan i a))))

theorem checked_parity (G : Grammar N A) (alphabet : List A) (full : ∀ a, a ∈ alphabet)
    (s t : List N) (c : Certificate N A) (ok : check G alphabet s t c = true) :
    ∀ w, run G s w = run G t w := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',
    List.mem_range] at ok
  obtain ⟨⟨start,eps⟩,closed⟩ := ok
  have all (m : Nat) : ∀ p ∈ c.rows, ∀ w : List A, w.length ≤ m →
      ∀ r, Eval G p r w = false := by
    induction m with
    | zero =>
      intro p hp w hw r
      have : w = [] := by simpa using hw
      rw [this,eval_nil,eps p hp];rfl
    | succ m ih =>
      intro p hp w hw r
      cases w with
      | nil => rw [eval_nil,eps p hp];rfl
      | cons a w =>
        rw [eval_cons,eps p hp,Bool.false_and,Bool.xor_false]
        obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hp
        have hm := closed i hi a (full a)
        rw [List.getElem?_eq_getElem hi,ei,Option.getD_some] at hm
        unfold Eval
        rw [matching hm]
        exact combine_ok G c.rows (c.plan i a) w
          (fun q hq u hu => ih q hq u (by simp at hw;omega)) r
  intro w
  have startIn : [s,t] ∈ c.rows := by
    cases hr : c.rows with
    | nil => simp [hr] at start
    | cons h l => simp [hr] at start; simp [start]
  have e := all w.length _ startIn w (Nat.le_refl _) []
  simp [Eval,sum] at e
  cases h1 : run G s w <;> cases h2 : run G t w <;> simp_all

theorem checked_equivalence (G : Grammar N A) (alphabet : List A) (full : ∀ a, a ∈ alphabet)
    (s t : List N) (c : Certificate N A) (ok : check G alphabet s t c = true)
    (hs : Unique G s) (ht : Unique G t) :
    ∀ w, Language G s w ↔ Language G t w := by
  intro w
  rw [← run_iff G s hs,← run_iff G t ht,checked_parity G alphabet full s t c ok w]

end Branch
#print axioms Branch.checked_equivalence
