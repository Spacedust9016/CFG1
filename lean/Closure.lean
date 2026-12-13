import Reduce
/-!
For each letter a adjoin a symbol τ a that reads that letter and pops.
This file gives an exact description of the semantic kernel for any
finite Greibach system with these symbols, via the degree filtration on
noncommuting stack polynomials. No determinism or unambiguity is needed.
-/
namespace Branch
variable {N A : Type}

theorem Modulo.renameLeft {rows : List (Poly N)} {p q : Poly N}
    (h : Modulo rows p q) (i : N) :
    Modulo rows (p.map (i :: ·)) (q.map (i :: ·)) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.map fun t => {t with before := i::t.before},?_⟩
  intro f
  rw [sum_map,sum_map,hu]
  simp [combine,List.flatMap_map,sum_bind,inside,sum_map]

theorem Modulo.formal {rows : List (Poly N)} {p q : Poly N}
    (h : ∀ f, sum p f = sum q f) : Modulo rows p q :=
  ⟨[],fun f => by simp [combine,sum,h]⟩

namespace Adic

def Literal [DecidableEq A] (G : Grammar N A) (τ : A → N) :=
  ∀ a b s w, run G (τ a :: s) (b :: w) = (if a = b then run G s w else false)

def rhs (G : Grammar N A) (τ : A → N) (abc : List A) (i : N) :=
  abc.flatMap fun a => (G i a).map (τ a :: ·)

def rel (G : Grammar N A) (τ : A → N) (abc : List A) (i : N) : Poly N :=
  [i] :: rhs G τ abc i

def rows (G : Grammar N A) (τ : A → N) (abc : List A) (ns : List N) :=
  ns.map (rel G τ abc)

/-- Membership modulo arbitrarily high stack degree. -/
def Approx (rs : List (Poly N)) (p : Poly N) (n : Nat) :=
  ∃ q, Modulo rs p q ∧ ∀ t ∈ q, n ≤ t.length

def ClosedIdeal (rs : List (Poly N)) (p : Poly N) := ∀ n, Approx rs p n

def unfoldOne (G : Grammar N A) (τ : A → N) (abc : List A) : List N → Poly N
  | [] => [[]]
  | i::t => inside [] (rhs G τ abc i) t

def expand (G : Grammar N A) (τ : A → N) (abc : List A) (p : Poly N) :=
  abc.flatMap fun a => (deriv G a p).map (τ a :: ·)

theorem one (G : Grammar N A) (τ : A → N) (abc : List A) (s : List N) (f : List N → Bool) :
    sum (unfoldOne G τ abc s) f =
      ((s.isEmpty && f []) ^^ sum abc (fun a => sum (step G a s) (fun t => f (τ a :: t)))) := by
  cases s with
  | nil => simp [unfoldOne,sum,step,sum_zero]
  | cons i t =>
    simp [unfoldOne,inside,rhs,sum_map,sum_bind,step]

theorem unfold_mod (G : Grammar N A) (τ : A → N) (abc : List A) (ns : List N)
    (full : ∀ i, i ∈ ns) (p : Poly N) (h0 : nullable p = false) :
    Modulo (rows G τ abc ns) p (expand G τ abc p) := by
  have h : Modulo (rows G τ abc ns) p (p.flatMap (unfoldOne G τ abc)) := by
    apply Modulo.bind
    intro s _
    cases s with
    | nil => exact .refl _ _
    | cons i t =>
      exact Modulo.replace [] [i] t (rhs G τ abc i) (List.mem_map.mpr ⟨i,full i,rfl⟩)
  apply h.trans
  apply Modulo.formal
  intro f
  simp only [sum_bind,one,sum_xor,sum_and,show sum p List.isEmpty = false from h0,
    Bool.false_and,Bool.false_xor,expand,sum_map,deriv]
  rw [swap_sum]

theorem approx_sum (rs : List (Poly N)) (p q : Poly N) (n : Nat)
    (hp : Approx rs p n) (hq : Approx rs q n) : Approx rs (p ++ q) n := by
  obtain ⟨p',e,f⟩ := hp
  obtain ⟨q',u,v⟩ := hq
  exact ⟨p' ++ q',e.plus u,fun t ht => (List.mem_append.mp ht).elim (f t) (v t)⟩

theorem approx_expand (G : Grammar N A) (τ : A → N) (abc : List A) (p : Poly N)
    (rs : List (Poly N)) (n : Nat) (h : ∀ a, Approx rs (deriv G a p) n) :
    Approx rs (expand G τ abc p) (n+1) := by
  induction abc with
  | nil => exact ⟨[],.refl _ _,by simp⟩
  | cons a l ih =>
    apply approx_sum _ _ _ _ _ ih
    obtain ⟨q,e,d⟩ := h a
    refine ⟨_,e.renameLeft (τ a),?_⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact Nat.succ_le_succ (d s hs)

theorem deep_of_short (G : Grammar N A) (τ : A → N) (abc : List A) (ns : List N)
    (full : ∀ i, i ∈ ns) (p : Poly N) (n : Nat)
    (h : ∀ w : List A, w.length < n → sem G p w = false) :
    Approx (rows G τ abc ns) p n := by
  induction n generalizing p with
  | zero => exact ⟨p,.refl _ _,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    have dh (a : A) : ∀ w : List A, w.length < n → sem G (deriv G a p) w = false := by
      intro w hw;rw [sem_deriv];exact h (a::w) (Nat.succ_lt_succ hw)
    obtain ⟨q,e,d⟩ := approx_expand G τ abc p _ n (fun a => ih _ (dh a))
    exact ⟨q,(unfold_mod G τ abc ns full p (h [] (Nat.zero_lt_succ n))).trans e,d⟩

theorem arbitrarily_deep (G : Grammar N A) (τ : A → N) (abc : List A) (ns : List N)
    (full : ∀ i, i ∈ ns) (p : Poly N) (h : Vanish G p) :
    ClosedIdeal (rows G τ abc ns) p :=
  fun n => deep_of_short G τ abc ns full p n (fun w _ => h w)

theorem too_long (G : Grammar N A) (s : List N) (w : List A)
    (h : w.length < s.length) : run G s w = false := by
  induction w generalizing s with
  | nil => cases s <;> simp_all [run]
  | cons a w ih =>
    cases s with
    | nil => contradiction
    | cons i t =>
      rw [run,step,sum_map]
      apply sum_zero
      intro u; apply ih
      simp at h ⊢;omega

theorem short_of_deep (G : Grammar N A) (rs : List (Poly N)) (p : Poly N)
    (ok : ∀ r ∈ rs, Vanish G r) (n : Nat) (h : Approx rs p n)
    (w : List A) (hw : w.length < n) : sem G p w = false := by
  obtain ⟨q,e,d⟩ := h
  rw [e.sound G ok]
  unfold sem
  exact (sum_congr q _ (fun _ => false) (fun t ht => too_long G t w (Nat.lt_of_lt_of_le hw (d t ht)))).trans
    (sum_zero _ _ (by simp))

variable [DecidableEq A]

theorem rel_vanish (G : Grammar N A) (τ : A → N) (ht : Literal G τ)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc) (i : N) :
    Vanish G (rel G τ abc i) := by
  intro w
  rw [rel,sem_cons,sx]
  suffices he : sem G (rhs G τ abc i) w = lit G [i] w by rw [he,Bool.xor_self]
  unfold sem rhs
  rw [sum_bind]
  cases w with
  | nil => apply sum_zero;intro a;rw [sum_map];apply sum_zero;intro t;rfl
  | cons b w =>
    have bit (l : List A) (nod : l.Nodup) (mem : b ∈ l) :
        sum l (fun x => decide (b = x)) = true := by
      induction l with
      | nil => contradiction
      | cons a l ih =>
        obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nod
        rcases List.mem_cons.mp mem with rfl|hb
        · have z := sum_congr l (fun x => decide (b = x)) (fun _ => false)
            (fun x hx => decide_eq_false (by intro e;exact ne (e ▸ hx)))
          rw [sum,z,sum_zero _ _ (by simp)];simp
        · have ne' : b ≠ a := by intro e;exact ne (e ▸ hb)
          rw [sum,ih nd' hb];simp [ne']
    have obs (a : A) : sum ((G i a).map (τ a :: ·)) (fun s => run G s (b::w)) =
        (decide (b = a) && run G [i] (b::w)) := by
      rw [sum_map]
      unfold Literal at ht
      simp only [ht]
      by_cases e : a = b
      · subst a;simp [run,step,sum_map]
      · simp [e,Ne.symm e,sum_zero]
    simp only [obs,sum_and,bit abc nd (all b),Bool.true_and,lit]

theorem finite_depth (G : Grammar N A) (τ : A → N) (ht : Literal G τ)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns) (p : Poly N) (n : Nat) :
    (∀ w : List A, w.length < n → sem G p w = false) ↔ Approx (rows G τ abc ns) p n := by
  refine ⟨deep_of_short G τ abc ns full p n,short_of_deep G _ p ?_ n⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact rel_vanish G τ ht abc nd all i

theorem kernel_closure (G : Grammar N A) (τ : A → N) (ht : Literal G τ)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns) (p : Poly N) :
    Vanish G p ↔ ClosedIdeal (rows G τ abc ns) p := by
  refine ⟨arbitrarily_deep G τ abc ns full p,?_⟩
  intro h w
  exact (finite_depth G τ ht abc nd all ns full p _).mpr (h (w.length+1)) w (Nat.lt_succ_self _)

end Adic
end Branch
#print axioms Branch.Adic.kernel_closure
