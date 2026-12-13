import Search
/-!
A recursive class in which stack identities have a finite basis.
The variables have a common observation letter u which pushes a return d,
and an exit letter for each variable. Other letters can branch freely.
Terminals are themselves available as stack symbols.
-/
namespace Expose
open Branch

inductive Letter (I K : Type)
  | up
  | down
  | exit (i : I)
  | extra (a : K)
  deriving DecidableEq, Repr

inductive Node (I K : Type)
  | var (i : I)
  | tag (a : Letter I K)
  deriving DecidableEq, Repr

variable {I K : Type}
abbrev St (I K : Type) := List (Node I K)
abbrev Body (I K : Type) := I → K → Poly (Node I K)
open Letter Node

abbrev U : Node I K := tag up
abbrev D : Node I K := tag down

variable [DecidableEq I] [DecidableEq K]
def grammar (B : Body I K) : Grammar (Node I K) (Letter I K)
  | tag a, b => if a = b then [[]] else []
  | var i, up => [[var i,D]]
  | var _, down => []
  | var i, exit j => if i = j then [[]] else []
  | var i, extra a => B i a

omit [DecidableEq I] [DecidableEq K] in
section

def Clean (s : St I K) := ∀ (l : St I K) (i : I) (r : St I K), s ≠ l ++ U :: var i :: D :: r

theorem clean_tail (x : Node I K) (s : St I K) (h : Clean (x::s)) : Clean s := by
  intro l i r e
  apply h (x::l) i r;rw [e]; rfl

theorem clean_D (s : St I K) (h : Clean s) : Clean (D::s) := by
  intro l i r e
  cases l with
  | nil => cases e
  | cons t l => exact h l i r (List.cons.inj e).2

def weight : St I K → Nat
  | [] => 0
  | var _ :: s => weight s + 1
  | tag _ :: s => weight s

def ds (k : Nat) (s : St I K) := List.replicate k D ++ s

theorem clean_ds (k : Nat) (s : St I K) (h : Clean s) : Clean (ds k s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [ds,List.replicate_succ,List.cons_append];exact clean_D _ ih

theorem weight_ds (k : Nat) (s : St I K) : weight (ds k s) = weight s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ds,List.replicate_succ,List.cons_append,weight];exact ih

end

/-- Effect of reading k copies of 'up' and then 'exit i', on stacks
    of length strictly less than k. No extra branch can participate. -/
def probe (i : I) : Nat → St I K → Option (St I K)
  | 0, _ => none
  | k+1, var j :: s => if j = i then some (ds (k+1) s) else none
  | k+1, tag up :: s => probe i k s
  | _+1, _ => none

def applyOpt (f : X → Bool) (u : Option X) := u.elim false f

theorem run_tag (B : Body I K) (a b : Letter I K) (s : St I K) (w : List (Letter I K)) :
    run (grammar B) (tag a :: s) (b :: w) =
      if a = b then run (grammar B) s w else false := by
  by_cases e : a = b <;> simp [run,step,grammar,e,sum]

theorem run_long (B : Body I K) (i j : I) (k : Nat) (s : St I K) (w : List (Letter I K)) :
    run (grammar B) (var j :: s) (List.replicate k up ++ exit i :: w) =
      if j = i then run (grammar B) (ds k s) w else false := by
  induction k generalizing s with
  | zero => by_cases e : j = i <;> simp [run,step,grammar,e,sum,ds]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,run,step,grammar]
    simp only [List.map_cons,List.map_nil,sum,Bool.xor_false,List.cons_append,List.nil_append]
    rw [ih,ds,ds,List.replicate_succ',List.append_assoc];rfl

theorem probe_eval (B : Body I K) (i : I) (k : Nat) (s : St I K)
    (h : s.length < k) (w : List (Letter I K)) :
    applyOpt (fun t => run (grammar B) t w) (probe i k s) =
      run (grammar B) s (List.replicate k up ++ exit i :: w) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases s with
    | nil => rw [List.replicate_succ,List.cons_append];rfl
    | cons t s =>
      cases t with
      | var j =>
        rw [run_long,probe]
        split <;> rfl
      | tag a =>
        rw [List.replicate_succ,List.cons_append,run_tag]
        cases a with
        | up => rw [probe,if_pos rfl]; exact ih s (by simpa using h)
        | down | exit | extra => simp [probe,applyOpt]

omit [DecidableEq K] in
theorem probe_smaller (i : I) (k : Nat) (s t : St I K) (h : Clean s)
    (e : probe i k s = some t) : Clean t ∧ weight t < weight s := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      cases x with
      | var j =>
        rw [probe] at e;split at e
        · cases e
          exact ⟨clean_ds _ _ (clean_tail _ _ h),by rw [weight_ds,weight];omega⟩
        · contradiction
      | tag a =>
        cases a with
        | up => exact ih s (clean_tail _ _ h) e
        | down | exit | extra => contradiction

omit [DecidableEq K] in
/-- If one literal up preceded the exposed variable, obtaining a full
    complement of return symbols would require the forbidden factor U X D. -/
theorem probe_unique (i : I) (k : Nat) (s r : St I K)
    (h : Clean s) (e : probe i k s = some (ds k r)) : s = var i :: r := by
  induction k generalizing s r with
  | zero => contradiction
  | succ k ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      cases x with
      | var j =>
        rw [probe] at e;split at e
        · rename_i he
          have hsr : s = r := List.append_cancel_left (Option.some.inj e)
          rw [he,hsr]
        · contradiction
      | tag a =>
        cases a with
        | up =>
          have he : ds (k+1) r = ds k (D::r) := by
            rw [ds,ds,List.replicate_succ',List.append_assoc];rfl
          rw [probe,he] at e
          have es := ih s (D::r) (clean_tail _ _ h) e
          exact False.elim (h [] i r (by rw [es];rfl))
        | down | exit | extra => contradiction

section
variable {X : Type}

theorem sum_filterMap (p : List X) (g : X → Option X) (f : X → Bool) :
    sum (p.filterMap g) f = sum p (fun x => applyOpt f (g x)) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases e : g x <;> simp [List.filterMap_cons,e,applyOpt,sum,ih]

theorem norm_sub [DecidableEq X] (p : Poly X) (s : List X) (hs : s ∈ norm p) :
    s ∈ p := by
  induction p with
  | nil => contradiction
  | cons t p ih =>
    change s ∈ toggle t (norm p) at hs
    unfold toggle at hs
    split at hs
    · exact List.mem_cons_of_mem _ (ih (List.mem_of_mem_erase hs))
    · rcases List.mem_cons.mp hs with rfl|e
      · simp
      · exact List.mem_cons_of_mem _ (ih e)

theorem bound (p : List X) (f : X → Nat) : ∃ n, ∀ t ∈ p, f t < n := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons t p ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+f t+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · omega
    · have := hn x e;omega
end

def cut (a : Letter I K) : St I K → Option (St I K)
  | tag b :: s => if a = b then some s else none
  | _ => none

def Trivial (p : Poly (Node I K)) := ∀ f, sum p f = false

/-- Reduced stacks admit no nontrivial finite linear dependency.
    First eliminate stacks starting in a variable by a long probe. Once
    they are gone, a literal derivative decreases the length bound. -/
theorem clean_independent (B : Body I K) (p : Poly (Node I K))
    (normal : ∀ s ∈ p, Clean s) (zero : Vanish (grammar B) p) : Trivial p := by
  obtain ⟨n,hn⟩ := bound p weight
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨m,hm⟩ := bound p List.length
    induction m using Nat.strongRecOn generalizing p with
    | ind m shorter =>
      let q := norm p
      have sub : ∀ t ∈ q, t ∈ p := norm_sub p
      have nod : q.Nodup := norm_nodup _
      have hq : Vanish (grammar B) q := by
        intro w;unfold sem q;rw [norm_sum];exact zero w
      have noVar (i : I) (r : St I K) (mem : var i :: r ∈ q) : False := by
        let k := m+1
        let qs := q.filterMap (probe i k)
        have smaller (u : St I K) (hu : u ∈ qs) : Clean u ∧ weight u < n-1 := by
          obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hu
          obtain ⟨hc,hw⟩ := probe_smaller _ _ _ _ (normal _ (sub _ hs)) he
          have := hn s (sub s hs)
          exact ⟨hc,by omega⟩
        have z : Vanish (grammar B) qs := by
          intro w
          unfold sem qs
          rw [sum_filterMap]
          apply Eq.trans _ (hq (List.replicate k up ++ exit i :: w))
          apply sum_congr
          intro s hs
          exact probe_eval B i k s (Nat.lt_succ_of_lt (hm s (sub s hs))) w
        have pos := hn _ (sub _ mem)
        have tt := ih (n-1) (by omega) qs (fun u hu => (smaller u hu).1) z (fun u hu => (smaller u hu).2)
        have hit := tt (fun s => decide (ds k r = s))
        unfold qs at hit
        rw [sum_filterMap] at hit
        have eq : sum q (fun s => applyOpt (fun u => decide (ds k r = u)) (probe i k s)) =
            sum q (fun s => decide (var i::r = s)) := by
          apply sum_congr
          intro s hs
          by_cases e : var i::r = s
          · subst s; simp [k,probe,applyOpt]
          · cases ex : probe i k s with
            | none => simp [applyOpt,e]
            | some v =>
              have ne : ds k r ≠ v := by
                intro he
                subst v
                exact e (probe_unique _ _ _ _ (normal _ (sub _ hs)) ex).symm
              simp [applyOpt,ne,e]
        rw [eq,unique_bit _ _ nod mem] at hit
        contradiction
      have noNil (mem : [] ∈ q) : False := by
        have e := hq []
        unfold sem at e
        rw [sum_congr _ _ (fun s => decide ([] = s)) (by intro s _;cases s <;> rfl),
          unique_bit _ _ nod mem] at e
        contradiction
      have noTag (a : Letter I K) (r : St I K) (mem : tag a :: r ∈ q) : False := by
        let qs := q.filterMap (cut a)
        have info (u : St I K) (hu : u ∈ qs) : Clean u ∧ weight u < n ∧ u.length < m-1 := by
          obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hu
          cases s with
          | nil => contradiction
          | cons x s =>
            cases x with
            | var => contradiction
            | tag b =>
              rw [cut] at he;split at he
              · cases he
                have len := hm _ (sub _ hs)
                exact ⟨clean_tail _ _ (normal _ (sub _ hs)),hn (tag b :: u) (sub _ hs),by simp at len;omega⟩
              · contradiction
        have z : Vanish (grammar B) qs := by
          intro w
          unfold sem qs
          rw [sum_filterMap]
          apply Eq.trans _ (hq (a::w))
          apply sum_congr
          intro s hs
          cases s with
          | nil => rfl
          | cons x s =>
            cases x with
            | var i => exact False.elim (noVar i s hs)
            | tag b => by_cases e : a = b <;> simp [cut,e,Ne.symm,applyOpt,run_tag]
        have pos := hm _ (sub _ mem)
        have tt := shorter (m-1) (by omega) qs (fun u hu => (info u hu).1) z
          (fun u hu => (info u hu).2.1) (fun u hu => (info u hu).2.2)
        have hit := tt (fun s => decide (r = s))
        unfold qs at hit
        rw [sum_filterMap] at hit
        have eq : sum q (fun s => applyOpt (fun u => decide (r = u)) (cut a s)) =
            sum q (fun s => decide (tag a :: r = s)) := by
          apply sum_congr
          intro s _
          cases s with
          | nil => rfl
          | cons x s =>
            cases x with
            | var => rfl
            | tag b => by_cases e : a = b <;> simp [cut,e,applyOpt]
        rw [eq,unique_bit _ _ nod mem] at hit
        contradiction
      have empty : q = [] := by
        cases eq : q with
        | nil => rfl
        | cons s t =>
          have mem : s ∈ q := by rw [eq];simp
          cases s with
          | nil => exact False.elim (noNil mem)
          | cons x s =>
            cases x with
            | var i => exact False.elim (noVar i s mem)
            | tag a => exact False.elim (noTag a s mem)
      intro f
      rw [← norm_sum,show norm p = [] from empty];rfl
end Expose
#print axioms Expose.clean_independent
