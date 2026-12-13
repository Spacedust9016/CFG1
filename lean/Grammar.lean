import Cutoff

/-! Decision procedure for a class of unambiguous linear grammars.
    A word is encoded by (w,u), read as w # u, with a fresh delimiter.
    The input grammar contains the two sets of rules on a joint state set.
    Repeated outputs count as separate parses until the unambiguity step. -/
namespace Spine
variable {A B : Type} {n : Nat}

abbrev Row (A : Type) (n : Nat) := List (Fin n × List A)

structure Grammar (A B : Type) (n : Nat) where
  /-- Xᵢ → # u -/
  base : Fin n → List (List A)
  /-- Xᵢ → b Xⱼ u -/
  step : Fin n → B → Row A n

/-- Row entries (j,u) denote choices Xⱼ u. -/
def expand (r : Row A n) (x : Fin n → List (List A)) :=
  r.flatMap fun t => (x t.1).map (fun v => v ++ t.2)

def trees (G : Grammar A B n) : List B → Fin n → List (List A)
  | [] => G.base
  | b::w => fun i => expand (G.step i b) (trees G w)

/-- Start productions S → Xⱼ u. -/
def outputs (G : Grammar A B n) (r : Row A n) (w : List B) := expand r (trees G w)

def Unambig (G : Grammar A B n) (r : Row A n) := ∀ w, (outputs G r w).Nodup

def Equivalent (G : Grammar A B n) (r s : Row A n) :=
  ∀ w u, u ∈ outputs G r w ↔ u ∈ outputs G s w

variable [DecidableEq A]

def par : List (List A) → List A → Bool
  | [], _ => false
  | v::l, w => decide (v = w) ^^ par l w

theorem par_app (l m : List (List A)) (w : List A) :
    par (l ++ m) w = (par l w ^^ par m w) := by
  induction l with
  | nil => simp [par]
  | cons v l ih => simp [par,ih,Bool.xor_assoc]

theorem par_nodup (l : List (List A)) (h : l.Nodup) (w : List A) :
    par l w = true ↔ w ∈ l := by
  induction l with
  | nil => simp [par]
  | cons v l ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp h
    by_cases e : v = w
    · subst v
      have hz : par l w = false := Bool.eq_false_iff.mpr (fun h => hne ((ih ht).mp h))
      simp [par,hz]
    · simp [par,e,Ne.symm e,ih ht]

/-- Convolution with a single fixed right suffix, over the field of two elements. -/
def push (c : List A) (x : List A → Bool) : List A → Bool
  | [] => x [] && decide (c = [])
  | a::w => (x [] && decide (c = a :: w)) ^^ push c (fun u => x (a :: u)) w

theorem push_add (c : List A) (x y : List A → Bool) (w : List A) :
    push c (fun u => x u ^^ y u) w = (push c x w ^^ push c y w) := by
  induction w generalizing x y with
  | nil => by_cases h : c = [] <;> simp [push,h]
  | cons a w ih =>
    simp only [push,ih]
    by_cases h : c = a::w
    · simp [h,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    · simp [h]

@[simp] theorem push_zero (c w : List A) : push c (fun _ => false) w = false := by
  induction w <;> simp_all [push]

theorem push_delta (c v w : List A) :
    push c (fun u => decide (v = u)) w = decide (v ++ c = w) := by
  induction w generalizing v with
  | nil => cases v <;> simp [push]
  | cons a w ih =>
    cases v with
    | nil => simp [push]
    | cons b v =>
      by_cases he : b = a
      · subst b; simp [push,ih]
      · simp [push,he]

theorem par_map (c : List A) (l : List (List A)) (w : List A) :
    par (l.map (fun u => u ++ c)) w = push c (par l) w := by
  induction l with
  | nil => simp [par]
  | cons v l ih =>
    rw [List.map_cons,par,ih]
    have e : par (v :: l) = fun t => decide (v = t) ^^ par l t := rfl
    rw [e,push_add,push_delta]

def row (r : Row A n) (x : S A (Fin n)) (w : List A) : Bool :=
  match r with
  | [] => false
  | (i,c) :: rs => push c (fun u => x u i) w ^^ row rs x w

theorem row_add (r : Row A n) (x y : S A (Fin n)) (w : List A) :
    row r (add x y) w = (row r x w ^^ row r y w) := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨i,c⟩ := t
    simp only [row,ih,add,push_add]
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem row_empty (r : Row A n) (x : S A (Fin n)) (hx : x [] = z) :
    row r x [] = false := by
  induction r with
  | nil => rfl
  | cons t r ih => obtain ⟨i,c⟩ := t; simp [row,push,hx,z,ih]

theorem row_sub (r : Row A n) (x : S A (Fin n)) (hx : x [] = z)
    (a : A) (w : List A) : row r x (a::w) = row r (sub x a) w := by
  induction r with
  | nil => rfl
  | cons t r ih => obtain ⟨i,c⟩ := t; simp [row,push,hx,z,ih,sub]

def mat {I : Type} (rs : I → Row A n) (x : S A (Fin n)) : S A I :=
  fun w i => row (rs i) x w

theorem matLin {I : Type} (rs : I → Row A n) : Lin (mat rs) where
  plus x y := by funext w i; exact row_add _ _ _ _
  empty x e := by funext i; exact row_empty _ x e
  branch x e a := by funext w i; exact row_sub _ x e a w

def encode (x : Fin n → List (List A)) : S A (Fin n) := fun w i => par (x i) w

theorem par_expand (r : Row A n) (x : Fin n → List (List A)) (w : List A) :
    par (expand r x) w = row r (encode x) w := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨i,c⟩ := t
    simp only [expand,List.flatMap_cons,par_app,par_map,row]
    rw [← ih]
    rfl

def trans (G : Grammar A B n) (b : B) := mat (fun i => G.step i b)

theorem run_encode (G : Grammar A B n) (w : List B) :
    run (trans G) (encode G.base) w = encode (trees G w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [run,ih]; funext u i; exact (par_expand _ _ _).symm


def compareRows (r s : Row A n) := mat (fun _ : Unit => r ++ s)

theorem xorOff (x y : Bool) : (x ^^ y) = false ↔ (x = true ↔ y = true) := by
  cases x <;> cases y <;> decide

theorem observe (G : Grammar A B n) (r s : Row A n) (w : List B)
    (hr : (outputs G r w).Nodup) (hs : (outputs G s w).Nodup) :
    compareRows r s (run (trans G) (encode G.base) w) = zero ↔
    (∀ u, u ∈ outputs G r w ↔ u ∈ outputs G s w) := by
  rw [run_encode]
  have obs (u : List A) (k : Unit) :
      compareRows r s (encode (trees G w)) u k = false ↔
      (u ∈ outputs G r w ↔ u ∈ outputs G s w) := by
    change row (r ++ s) _ _ = false ↔ _
    rw [← par_expand]
    have e : expand (r ++ s) (trees G w) = outputs G r w ++ outputs G s w := by
      simp [expand,outputs]
    rw [e,par_app,xorOff,par_nodup _ hr,par_nodup _ hs]
  constructor
  · intro h u
    apply (obs u ()).mp
    rw [h]; rfl
  · intro h
    funext u k
    exact (obs u k).mpr (h u)

/-- For the promised class, equality is determined by finitely many left prefixes. -/
theorem grammar_cutoff (G : Grammar A B n) (r s : Row A n)
    (hr : Unambig G r) (hs : Unambig G s) :
    Equivalent G r s ↔ ∀ w : List B, w.length < n →
      ∀ u, u ∈ outputs G r w ↔ u ∈ outputs G s w := by
  constructor
  · exact fun h w _ => h w
  intro h w
  apply (observe G r s w (hr w) (hs w)).mp
  apply cutoff _ _ _ (fun b => matLin (fun i => G.step i b))
    (matLin (fun _ : Unit => r ++ s)) _ w
  intro t ht
  exact (observe G r s t (hr t) (hs t)).mpr (h t ht)

def shortWords (alphabet : List B) : Nat → List (List B)
  | 0 => []
  | m+1 => [] :: alphabet.flatMap (fun b => (shortWords alphabet m).map (b :: ·))

theorem shortWords_spec (abc : List B) (full : ∀ b, b ∈ abc) (w : List B) :
    w ∈ shortWords abc n ↔ w.length < n := by
  induction n generalizing w with
  | zero => simp [shortWords]
  | succ n ih =>
    cases w with
    | nil => simp [shortWords]
    | cons b w => simp [shortWords,List.mem_flatMap,List.mem_map,full,ih]

def same (l m : List (List A)) : Bool :=
  l.all (fun u => m.contains u) && m.all (fun u => l.contains u)

theorem same_spec (l m : List (List A)) :
    same l m = true ↔ ∀ u, u ∈ l ↔ u ∈ m := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨h,g⟩ u => ⟨h u,g u⟩,fun h => ⟨fun u => (h u).mp,fun u => (h u).mpr⟩⟩

/-- A total executable decision procedure. Correctness assumes unambiguous starts. -/
def check (abc : List B) (G : Grammar A B n) (r s : Row A n) : Bool :=
  (shortWords abc n).all fun w => same (outputs G r w) (outputs G s w)

theorem check_correct (abc : List B) (full : ∀ b, b ∈ abc) (G : Grammar A B n)
    (r s : Row A n) (hr : Unambig G r) (hs : Unambig G s) :
    check abc G r s = true ↔ Equivalent G r s := by
  rw [grammar_cutoff G r s hr hs]
  simp only [check,List.all_eq_true,shortWords_spec abc full,same_spec]

end Spine

#print axioms Spine.check_correct
