import Expose
namespace Branch
variable {N A : Type}
/-- The two polynomials differ by a finite sum of instances of the rows. -/
def Modulo (rows : List (Poly N)) (p q : Poly N) :=
  ∃ uses, ∀ f : List N → Bool, sum p f = (sum q f ^^ sum (combine rows uses) f)

theorem Modulo.refl (rows : List (Poly N)) (p : Poly N) : Modulo rows p p :=
  ⟨[],fun f => by simp [combine,sum]⟩

theorem Modulo.trans {rows : List (Poly N)} {p q r : Poly N}
    (a : Modulo rows p q) (b : Modulo rows q r) : Modulo rows p r := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨v ++ u,?_⟩
  intro f;rw [hu,hv,Bool.xor_assoc]
  simp [combine,List.flatMap_append,sum_append]

theorem Modulo.plus {rows : List (Poly N)} {p q r s : Poly N}
    (a : Modulo rows p q) (b : Modulo rows r s) : Modulo rows (p ++ r) (q ++ s) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨u ++ v,?_⟩
  intro f;rw [sum_append,sum_append,hu,hv]
  simp [combine,List.flatMap_append,sum_append,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem Modulo.bind {rows : List (Poly N)} (p : Poly N) (f : List N → Poly N)
    (h : ∀ s ∈ p, Modulo rows [s] (f s)) : Modulo rows p (p.flatMap f) := by
  induction p with
  | nil => exact .refl _ _
  | cons s p ih =>
    exact (h s (by simp)).plus (ih (fun t ht => h t (List.mem_cons_of_mem s ht)))

theorem Modulo.replace {rows : List (Poly N)} (l head r : List N) (rhs : Poly N)
    (h : (head :: rhs) ∈ rows) : Modulo rows [l ++ head ++ r] (inside l rhs r) := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  refine ⟨[⟨l,i,r⟩],?_⟩
  intro f
  simp [combine,List.getElem?_eq_getElem hi,he,inside,sum,Bool.xor_left_comm,
    Bool.xor_assoc,Bool.xor_comm]

theorem vanish_suffix (G : Grammar N A) (p : Poly N) (h : Vanish G p) (r : List N)
    (w : List A) : Eval G p r w = false := by
  have e : sem G p = fun _ => false := funext h
  have u := cat_sum G p (lit G r) w
  rw [e,cat_zero] at u
  simp only [← lit_cat] at u
  exact u.symm

theorem Modulo.sound {rows : List (Poly N)} {p q : Poly N} (h : Modulo rows p q)
    (G : Grammar N A) (ok : ∀ r ∈ rows, Vanish G r) : sem G p = sem G q := by
  obtain ⟨u,hu⟩ := h
  funext w
  have he := combine_ok G rows u w (fun r hr v _ s => vanish_suffix G r (ok r hr) s v) []
  simp only [Eval,List.append_nil] at he
  unfold sem;rw [hu,he,Bool.xor_false]

/-- Finite presentation from a verified reducer and a separation lemma. -/
theorem basis_of_reduce (G : Grammar N A) (rows : List (Poly N))
    (ok : ∀ r ∈ rows, Vanish G r) (f : Poly N → Poly N)
    (reduce : ∀ p, Modulo rows p (f p))
    (indep : ∀ p, Vanish G (f p) → ∀ g, sum (f p) g = false) : FiniteBasis G := by
  refine ⟨rows,ok,?_⟩
  intro p hp
  have h := reduce p
  have he := h.sound G ok
  have hz : Vanish G (f p) := by intro w;rw [← he];exact hp w
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun g => by rw [hu,indep p hz g,Bool.false_xor]⟩

end Branch

namespace Expose
open Branch Letter Node
variable {I K : Type}

inductive Split (s : St I K) where
  | done (h : Clean s)
  | hit (l : St I K) (i : I) (r : St I K) (h : s = l ++ U :: var i :: D :: r)

def descend (x : Node I K) (t : St I K)
    (h : ∀ i r, x::t ≠ U :: var i :: D :: r) (sub : Split t) : Split (x::t) :=
  match sub with
  | .done ok => .done (by
      intro l i r e
      cases l with
      | nil => exact h i r e
      | cons a l => exact ok l i r (List.cons.inj e).2)
  | .hit l i r e => .hit (x::l) i r (by simp [e])

def scan : (s : St I K) → Split s
  | [] => .done (by intro l i r e; cases l <;> contradiction)
  | x::t =>
    let sub := scan t
    match x,t,sub with
    | tag up, var i :: tag down :: r, _ => .hit [] i r rfl
    | tag up, var i :: tag up :: r, z => descend _ _ (by simp [D]) z
    | tag up, var i :: tag (exit j) :: r, z => descend _ _ (by simp [D]) z
    | tag up, var i :: tag (extra a) :: r, z => descend _ _ (by simp [D]) z
    | tag up, var i :: var j :: r, z => descend _ _ (by simp [D]) z
    | tag up, [var i], z => descend _ _ (by simp) z
    | tag up, tag a :: r, z => descend _ _ (by simp) z
    | tag up, [], z => descend _ _ (by simp) z
    | tag down, _, z => descend _ _ (by simp [U]) z
    | tag (exit i), _, z => descend _ _ (by simp [U]) z
    | tag (extra a), _, z => descend _ _ (by simp [U]) z
    | var i, _, z => descend _ _ (by simp [U]) z

def branch (B : Body I K) (i : I) (a : K) : Poly (Node I K) :=
  (B i a).map (tag (extra a) :: ·)

def rhs (B : Body I K) (ops : List K) (i : I) : Poly (Node I K) :=
  [var i] :: [tag (exit i)] :: ops.flatMap (branch B i)

def row (B : Body I K) (ops : List K) (i : I) : Poly (Node I K) :=
  [U,var i,D] :: rhs B ops i

def reduceOne (B : Body I K) (ops : List K) : Nat → St I K → Poly (Node I K)
  | 0,s => [s]
  | k+1,s => match scan s with
    | .done _ => [s]
    | .hit l i r _ => (inside l (rhs B ops i) r).flatMap (reduceOne B ops k)

def reduce (B : Body I K) (ops : List K) (p : Poly (Node I K)) :=
  p.flatMap (fun s => reduceOne B ops s.length s)

theorem reduceOne_mod (B : Body I K) (ops : List K) (ns : List I) (full : ∀ i, i ∈ ns)
    (fuel : Nat) (s : St I K) :
    Modulo (ns.map (row B ops)) [s] (reduceOne B ops fuel s) := by
  induction fuel generalizing s with
  | zero => exact .refl _ _
  | succ k ih =>
    rw [reduceOne]
    cases h : scan s with
    | done ok => exact .refl _ _
    | hit l i r e =>
      have ht := Modulo.replace (rows := ns.map (row B ops)) l [U,var i,D] r (rhs B ops i)
        (List.mem_map.mpr ⟨i,full i,rfl⟩)
      subst s
      simp only [List.append_assoc] at ht
      exact ht.trans (Modulo.bind _ _ (fun t _ => ih t))

theorem reduce_mod (B : Body I K) (ops : List K) (ns : List I) (full : ∀ i, i ∈ ns)
    (p : Poly (Node I K)) : Modulo (ns.map (row B ops)) p (reduce B ops p) :=
  Modulo.bind _ _ (fun s _ => reduceOne_mod B ops ns full _ s)

variable [DecidableEq I] [DecidableEq K]

def Safe (B : Body I K) := ∀ i a, ∀ t ∈ B i a, U ∉ t

omit [DecidableEq I] [DecidableEq K] in
theorem rhs_safe (B : Body I K) (ops : List K) (h : Safe B)
    (i : I) (v : St I K) (hv : v ∈ rhs B ops i) : U ∉ v := by
  simp only [rhs,List.mem_cons,List.mem_flatMap,branch,List.mem_map] at hv
  rcases hv with rfl|rfl|⟨a,_,s,hs,rfl⟩
  · simp [U]
  · simp [U]
  · exact fun e => (h i a s hs) ((List.mem_cons.mp e).resolve_left (by simp [U]))

theorem reduceOne_clean (B : Body I K) (ops : List K) (h : Safe B)
    (fuel : Nat) (s : St I K) (limit : s.count U ≤ fuel)
    (t : St I K) (ht : t ∈ reduceOne B ops fuel s) : Clean t := by
  induction fuel generalizing s with
  | zero =>
    rw [reduceOne,List.mem_singleton] at ht;subst t
    intro l i r e
    rw [e] at limit
    simp [List.count_append,List.count_cons,U] at limit
  | succ k ih =>
    rw [reduceOne] at ht
    cases eq : scan s with
    | done ok =>
      rw [eq] at ht
      exact (List.mem_singleton.mp ht).symm ▸ ok
    | hit l i r e =>
      rw [eq] at ht
      obtain ⟨u,hu,hut⟩ := List.mem_flatMap.mp ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      apply ih _ _ hut
      have hz : v.count U = 0 := List.count_eq_zero.mpr (rhs_safe B ops h i v hv)
      rw [e] at limit
      simp [List.count_append,List.count_cons,U,D] at limit
      rw [List.count_append,List.count_append,hz];unfold U;omega

theorem reduced (B : Body I K) (ops : List K) (h : Safe B)
    (p : Poly (Node I K)) (t : St I K) (ht : t ∈ reduce B ops p) : Clean t := by
  obtain ⟨s,hs,e⟩ := List.mem_flatMap.mp ht
  exact reduceOne_clean B ops h s.length s List.count_le_length t e

theorem extra_eval (B : Body I K) (ops : List K) (nd : ops.Nodup)
    (i : I) (a : Letter I K) (w : List (Letter I K)) :
    sem (grammar B) (ops.flatMap (branch B i)) (a::w) =
      match a with
      | extra k => if k ∈ ops then sem (grammar B) (B i k) w else false
      | _ => false := by
  have part (k : K) : sem (grammar B) (branch B i k) (a::w) =
      if extra k = a then sem (grammar B) (B i k) w else false := by
    unfold sem branch
    rw [sum_map]
    by_cases e : extra k = a
    · simp only [run_tag,if_pos e]
    · simp only [run_tag,if_neg e]
      exact sum_zero _ _ (by simp)
  induction ops with
  | nil => cases a <;> simp [sem,sum]
  | cons k l ih =>
    obtain ⟨ne,hl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,sem_add,sx,part,ih hl]
    cases a with
    | extra b =>
      by_cases e : k = b
      · subst b; simp [ne]
      · simp [e,Ne.symm e]
    | _ => simp

theorem row_valid (B : Body I K) (ops : List K) (nd : ops.Nodup)
    (full : ∀ k, k ∈ ops) (i : I) : Vanish (grammar B) (row B ops i) := by
  intro w
  cases w with
  | nil =>
    have hz : sem (grammar B) (ops.flatMap (branch B i)) [] = false := by
      unfold sem;rw [sum_bind];apply sum_zero;intro k;unfold branch;rw [sum_map]
      exact sum_zero _ _ (by intro s;rfl)
    rw [row,rhs,sem_cons,sem_cons,sem_cons]
    simp only [sx,hz];rfl
  | cons a w =>
    rw [row,rhs,sem_cons,sem_cons,sem_cons]
    simp only [sx,lit,extra_eval B ops nd i a w,run_tag]
    cases a with
    | up => simp [run,step,grammar,sum]
    | down => simp [run,step,grammar,sum]
    | exit j => by_cases e : i = j <;> simp [run,step,grammar,e,sum]
    | extra k => simp [full,run,step,grammar,sem]

theorem sound (B : Body I K) (ops : List K) (nd : ops.Nodup) (full : ∀ k, k ∈ ops)
    (ns : List I) (all : ∀ i, i ∈ ns) (p : Poly (Node I K)) :
    sem (grammar B) p = sem (grammar B) (reduce B ops p) := by
  apply (reduce_mod B ops ns all p).sound
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact row_valid B ops nd full i

theorem finite_basis (B : Body I K) (ops : List K) (nd : ops.Nodup) (full : ∀ k, k ∈ ops)
    (ns : List I) (all : ∀ i, i ∈ ns) (safe : Safe B) : FiniteBasis (grammar B) := by
  refine basis_of_reduce _ (ns.map (row B ops)) ?_ (reduce B ops)
    (reduce_mod B ops ns all) (fun p => clean_independent B _ (reduced B ops safe p))
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact row_valid B ops nd full i

def comparePoly (B : Body I K) (ops : List K) (p q : Poly (Node I K)) :=
  matchPoly (reduce B ops p) (reduce B ops q)

theorem exact_test (B : Body I K) (ops : List K) (nd : ops.Nodup) (full : ∀ k, k ∈ ops)
    (ns : List I) (all : ∀ i, i ∈ ns) (safe : Safe B) (p q : Poly (Node I K)) :
    comparePoly B ops p q = true ↔ sem (grammar B) p = sem (grammar B) q := by
  rw [sound B ops nd full ns all p,sound B ops nd full ns all q]
  constructor
  · intro yes; funext w; exact matching yes _
  · intro e
    have normal : ∀ t ∈ (reduce B ops p ++ reduce B ops q), Clean t := by
      intro t ht; rcases List.mem_append.mp ht with h|h
      · exact reduced B ops safe p t h
      · exact reduced B ops safe q t h
    have vanish : Vanish (grammar B) (reduce B ops p ++ reduce B ops q) := by
      intro w;rw [sem_add,e,sx,Bool.xor_self]
    apply same_match
    intro f
    have cancel := clean_independent B _ normal vanish f
    rw [sum_append] at cancel
    cases a : sum (reduce B ops p) f <;> cases b : sum (reduce B ops q) f <;>
      simp [a,b] at cancel ⊢

end Expose
#print axioms Expose.finite_basis
#print axioms Expose.exact_test
