import Dual

namespace Branch
variable {A N X Y Z : Type}
def Vanish (G : Grammar N A) (p : Poly N) := ∀ w, sem G p w = false

/-- A sufficient algebraic hypothesis on the grammar, independent of the
    two queried stacks. No finite generating list needs to be supplied to
    the executable algorithm. -/
def FiniteBasis (G : Grammar N A) :=
  ∃ rows : List (Poly N), (∀ p ∈ rows, Vanish G p) ∧
    ∀ p, Vanish G p → ∃ uses, ∀ f : List N → Bool, sum p f = sum (combine rows uses) f

theorem same_match [DecidableEq N] (p q : Poly N)
    (e : ∀ f : List N → Bool, sum p f = sum q f) : matchPoly p q = true := by
  unfold matchPoly
  cases h : norm (p ++ q) with
  | nil => rfl
  | cons s l =>
    have hh := unique_bit s _ (norm_nodup (p ++ q)) (by rw [h];simp)
    rw [norm_sum,sum_append,e,Bool.xor_self] at hh
    contradiction

def bump (t : Use N) : Use N := ⟨t.before,t.index + 1,t.after⟩

theorem bump_combine (p : Poly N) (rows : List (Poly N)) (uses : List (Use N)) :
    combine (p::rows) (uses.map bump) = combine rows uses := by
  simp [combine,List.flatMap_map,bump]

theorem from_basis [DecidableEq N] (G : Grammar N A) (s t : List N) (abc : List A)
    (basis : FiniteBasis G) (eq : ∀ w, run G s w = run G t w) :
    ∃ c, check G abc s t c = true := by
  classical
  obtain ⟨rows,hz,gen⟩ := basis
  let ps := [s,t] :: rows
  have all (p) (hp : p ∈ ps) : Vanish G p := by
    rcases List.mem_cons.mp hp with rfl|h
    · intro w;simp [sem,sum,eq w]
    · exact hz p h
  have sub (i : Nat) (a : A) : ∃ l, matchPoly (deriv G a (ps[i]?.getD [])) (combine ps l) = true := by
    cases e : ps[i]? with
    | none => exact ⟨[],rfl⟩
    | some p =>
      have h := all p (List.mem_of_getElem? e)
      have hd : Vanish G (deriv G a p) := by
        intro w;rw [sem_deriv];exact h (a::w)
      obtain ⟨uses,hu⟩ := gen _ hd
      refine ⟨uses.map bump,?_⟩
      rw [show ps = [s,t]::rows from rfl,bump_combine]
      exact same_match _ _ hu
  refine ⟨⟨ps,fun i a => Classical.choose (sub i a)⟩,?_⟩
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true']
  exact ⟨⟨rfl,fun p hp => all p hp []⟩,fun i _ a _ => Classical.choose_spec (sub i a)⟩

structure Pool (X : Type) where
  atSize : Nat → List X
  complete : ∀ x, ∃ k, ∀ n, k ≤ n → x ∈ atSize n

def finitePool (xs : List X) (h : ∀ x, x ∈ xs) : Pool X :=
  ⟨fun _ => xs,fun x => ⟨0,fun _ _ => h x⟩⟩

def nums : Pool Nat :=
  ⟨fun n => List.range (n+1),fun x => ⟨x,fun n h => List.mem_range.mpr (by omega)⟩⟩

def wordsTo (l : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap fun x => (wordsTo l n).map (x :: ·)

theorem words_cover (l : List X) (w : List X) (n : Nat) (hn : w.length ≤ n)
    (h : ∀ x ∈ w, x ∈ l) : w ∈ wordsTo l n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hn
    simp [this,wordsTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsTo]
    | cons x w =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x,h x (by simp),List.mem_map.mpr
        ⟨w,ih w (by simpa using hn) (fun y hy => h y (by simp [hy])),rfl⟩⟩

theorem uniform (l : List X) (P : X → Nat → Prop)
    (h : ∀ x ∈ l, ∃ k, ∀ n, k ≤ n → P x n) :
    ∃ k, ∀ n, k ≤ n → ∀ x ∈ l, P x n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨u,hu⟩ := h x (by simp)
    obtain ⟨v,hv⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨u+v,?_⟩
    intro n hn y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact hu n (by omega)
    · exact hv n (by omega) y e

def Pool.lists (p : Pool X) : Pool (List X) where
  atSize n := wordsTo (p.atSize n) n
  complete l := by
    obtain ⟨k,hk⟩ := uniform l (fun x n => x ∈ p.atSize n) (fun x _ => p.complete x)
    exact ⟨k+l.length,fun n hn => words_cover _ _ _ (by omega) (hk n (by omega))⟩

def usesPool (p : Pool N) : Pool (Use N) where
  atSize n := (p.lists.atSize n).flatMap fun l =>
    (nums.atSize n).flatMap fun i => (p.lists.atSize n).map (fun r => ⟨l,i,r⟩)
  complete t := by
    obtain ⟨l,hl⟩ := p.lists.complete t.before
    obtain ⟨r,hr⟩ := p.lists.complete t.after
    obtain ⟨i,hi⟩ := nums.complete t.index
    refine ⟨l+r+i,?_⟩
    intro n hn
    exact List.mem_flatMap.mpr ⟨_,hl n (by omega),List.mem_flatMap.mpr
      ⟨_,hi n (by omega),List.mem_map.mpr ⟨_,hr n (by omega),rfl⟩⟩⟩

variable [DecidableEq N]
def fits (G : Grammar N A) (rows : List (Poly N)) (i : Nat) (a : A) (l : List (Use N)) :=
  matchPoly (deriv G a (rows[i]?.getD [])) (combine rows l)

def guess (G : Grammar N A) (rows : List (Poly N)) (p : Pool N) (n : Nat) : Certificate N A :=
  ⟨rows,fun i a => (((usesPool p).lists.atSize n).find? (fits G rows i a)).getD []⟩

def positive (G : Grammar N A) (s t : List N) (abc : List A) (p : Pool N) (n : Nat) : Bool :=
  (p.lists.lists.lists.atSize n).any fun rows => check G abc s t (guess G rows p n)

def negative (G : Grammar N A) (s t : List N) (abc : List A) (n : Nat) : Bool :=
  (wordsTo abc n).any fun w => run G s w != run G t w

theorem pos_complete (G : Grammar N A) (s t : List N) (abc : List A) (p : Pool N)
    (c : Certificate N A) (ok : check G abc s t c = true) :
    ∃ n, positive G s t abc p n = true := by
  obtain ⟨u,hu⟩ := p.lists.lists.lists.complete c.rows
  let P := fun i a n => c.plan i a ∈ (usesPool p).lists.atSize n
  obtain ⟨v,hv⟩ := uniform (List.range c.rows.length) (fun i n => ∀ a ∈ abc, P i a n)
    (fun i _ => uniform abc (P i) (fun a _ => (usesPool p).lists.complete _))
  let n := u+v
  refine ⟨n,List.any_eq_true.mpr ⟨_,hu n (by unfold n;omega),?_⟩⟩
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro i hi a ha
  have found : fits G c.rows i a (c.plan i a) = true := ok.2 i hi a ha
  change fits G c.rows i a ((((usesPool p).lists.atSize n).find? (fits G c.rows i a)).getD []) = true
  cases e : ((usesPool p).lists.atSize n).find? (fits G c.rows i a) with
  | none => exact False.elim ((List.find?_eq_none.mp e) _ (hv n (by unfold n;omega) i hi a ha) found)
  | some l => exact List.find?_some e


omit [DecidableEq N] in
theorem negative_iff (G : Grammar N A) (s t : List N) (abc : List A)
    (full : ∀ a, a ∈ abc) :
    (∃ n, negative G s t abc n = true) ↔ ¬∀ w, run G s w = run G t w := by
  classical
  simp only [negative,List.any_eq_true,bne_iff_ne,Classical.not_forall]
  constructor
  · rintro ⟨_,w,_,h⟩;exact ⟨w,h⟩
  · rintro ⟨w,h⟩;exact ⟨w.length,w,words_cover _ _ _ (Nat.le_refl _) (fun a _ => full a),h⟩

theorem pos_iff (G : Grammar N A) (s t : List N) (abc : List A) (p : Pool N) :
    (∃ n, positive G s t abc p n = true) ↔ ∃ c, check G abc s t c = true := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨rows,_,ok⟩ := List.any_eq_true.mp h
    exact ⟨_,ok⟩
  · rintro ⟨c,h⟩;exact pos_complete G s t abc p c h

/-- Find a hit, given only a proof (erased at run time) that one exists. -/
private def seek (p : Nat → Bool) (h : ∃ k, p k = true) (n : Nat)
    (hn : n ≤ Classical.choose h) :
    {k : Nat // p k = true} :=
  if e : p n = true then ⟨n,e⟩
  else
    have lt : n < Classical.choose h := by
      have ne : n ≠ Classical.choose h := fun en => e (by rw [en];exact Classical.choose_spec h)
      omega
    seek p h (n+1) lt
termination_by (Classical.choose h) - n
decreasing_by omega

/-- Pair-specific proof obligation. This can be weaker than FiniteBasis,
    since it need only cover one equation. -/
def Certifiable (G : Grammar N A) (s t : List N) (abc : List A) :=
  (∀ w, run G s w = run G t w) → ∃ c, check G abc s t c = true

def decideIf (G : Grammar N A) (s t : List N) (abc : List A) (full : ∀ a, a ∈ abc)
    (p : Pool N) (h : Certifiable G s t abc) :
    Decidable (∀ w, run G s w = run G t w) :=
  let test := fun n => negative G s t abc n || positive G s t abc p n
  have halts : ∃ n, test n = true := by
    classical
    by_cases e : ∀ w, run G s w = run G t w
    · obtain ⟨n,en⟩ := (pos_iff G s t abc p).mpr (h e)
      exact ⟨n, by simp [test,en]⟩
    · obtain ⟨n,en⟩ := (negative_iff G s t abc full).mpr e
      exact ⟨n, by simp [test,en]⟩
  let hit := seek test halts 0 (Nat.zero_le _)
  if e : negative G s t abc hit.val = true then
    isFalse ((negative_iff G s t abc full).mp ⟨_,e⟩)
  else isTrue (by
    have yes : positive G s t abc p hit.val = true :=
      (Bool.or_eq_true_iff.mp hit.property).resolve_left e
    obtain ⟨c,ok⟩ := (pos_iff G s t abc p).mp ⟨_,yes⟩
    exact checked_parity G abc full s t c ok)

/-- The input contains no supplied basis, search cutoff or equivalence oracle.
    The proof argument states only existence of a finite generating set. -/
def decideWithBasis (G : Grammar N A) (s t : List N)
    (abc : List A) (full : ∀ a, a ∈ abc) (ns : List N) (cover : ∀ i, i ∈ ns)
    (basis : FiniteBasis G) (hs : Unique G s) (ht : Unique G t) :
    Decidable (∀ w, Language G s w ↔ Language G t w) :=
  have same : (∀ w, run G s w = run G t w) ↔ (∀ w, Language G s w ↔ Language G t w) := by
    apply forall_congr';intro w
    rw [← run_iff G s hs,← run_iff G t ht]
    cases run G s w <;> cases run G t w <;> decide
  match decideIf G s t abc full (finitePool ns cover) (from_basis G s t abc basis) with
  | isTrue e => isTrue (same.mp e)
  | isFalse e => isFalse (fun yes => e (same.mpr yes))

/- Independent semantics give a simple instance of the hypothesis. -/
omit [DecidableEq N] in
theorem faithful_basis (G : Grammar N A) (hf : Faithful G) : FiniteBasis G := by
  refine ⟨[],by simp,?_⟩
  intro p h
  exact ⟨[],hf p [] (funext h)⟩

end Branch
#print axioms Branch.decideWithBasis
