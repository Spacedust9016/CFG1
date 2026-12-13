import ReplayGuard

/-! Read a grammar through a second grammar of blocks. The block
definitions need only be true semantically. Their proofs are built
simultaneously with the claims using them. -/
namespace Branch.Block
open Adic
variable {I N A : Type} {G : Grammar N A} {H : Grammar N I}
  {B : I → Poly N} {bs : List I} {es : List (Poly (N ⊕ A))}
  {ps : List (Poly N)} {p q : Poly N}

def Same (ps : List (Poly N)) (p : Poly N) :=
  ∃ q ∈ ps, ∀ f, sum p f = sum q f

def image (H : Grammar N I) (B : I → Poly N) (bs : List I) (p : Poly N) :=
  bs.flatMap fun i => times (B i) (deriv H i p)

def law (H : Grammar N I) (B : I → Poly N) (bs : List I) (x : N) :=
  [x] :: image H B bs [[x]]

def Models (G : Grammar N A) (H : Grammar N I) (B : I → Poly N) (bs : List I) :=
  ∀ x, Vanish G (law H B bs x)

def Proper (B : I → Poly N) := ∀ i, ∀ l ∈ B i, l ≠ []

/-- Obligations at the boundary between real letters and blocks. -/
def border (H : Grammar N I) (B : I → Poly N) (bs : List I)
    (G : Grammar N A) (ns : List N) (abc : List A) :=
  ns.flatMap fun x => abc.map fun a => deriv G a (law H B bs x)

theorem border_valid (h : Models G H B bs) (ns : List N) (abc : List A)
    (p : Poly N) (hp : p ∈ border H B bs G ns abc) : Vanish G p := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  intro w;rw [sem_deriv];exact h x (a::w)

theorem unfold_law [DecidableEq A] (G : Grammar N A)
    (abc : List A) (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ i, i ∈ ns) (p : Poly N)
    (hp : Vanish G p) (d : ∀ a ∈ abc, Same ps (deriv G a p)) :
    LiftLink (equations G abc ns) ps p [] := by
  have e0 : nullable (p.map (embed (A := A))) = false := by
    rw [nullable,sum_map]
    exact (sum_congr _ _ List.isEmpty (by intro s _;cases s <;> rfl)).trans (hp [])
  unfold LiftLink
  apply (Link.ofMod (unfold_mod (extend G) Sum.inr abc _ (cover ns abc full all) _ e0)).trans
  apply Link.close
  intro a ha
  obtain ⟨q,hq,eq⟩ := d a ha
  have m : q.map (embed (A := A)) ∈ liftRows ps := List.mem_map.mpr ⟨q,hq,rfl⟩
  refine Link.trans (.formal ?_) (.call m [.inr a] [] (.inl (by simp)))
  intro f;simp only [sum_map,lift_deriv,eq,inside,List.append_nil,List.singleton_append]

def replaceHead (H : Grammar N I) (B : I → Poly N) (bs : List I) (s : List N) :=
  match s with
  | [] => [[]]
  | x::r => inside [] (image H B bs [[x]]) r

theorem replace_sum (H : Grammar N I) (B : I → Poly N) (bs : List I)
    (p : Poly N) (zero : nullable p = false) (f : List N → Bool) :
    sum (p.flatMap (replaceHead H B bs)) f = sum (image H B bs p) f := by
  have one (s : List N) : sum (replaceHead H B bs s) f =
      ((s.isEmpty && f []) ^^ sum bs (fun i =>
        sum (step H i s) (fun t => sum (B i) (fun l => f (l++t))))) := by
    cases s with
    | nil => simp [replaceHead,sum,step,sum_zero]
    | cons x r =>
      simp [replaceHead,inside,sum_map,image,sum_bind,sum_times,deriv,step]
      apply sum_congr;intro i _;rw [swap_sum]
  rw [sum_bind]
  simp only [one,sum_xor,sum_and,show sum p List.isEmpty = false from zero,
    Bool.false_and,Bool.false_xor,image,sum_bind,sum_times,deriv]
  rw [swap_sum]
  apply sum_congr;intro i _;rw [swap_sum (B i)]
  apply sum_congr;intro s _;rw [swap_sum]

theorem split (H : Grammar N I) (B : I → Poly N) (bs : List I)
    (p : Poly N) (zero : nullable p = false)
    (laws : ∀ x, LiftLink es ps (law H B bs x) []) :
    LiftLink es ps p (image H B bs p) := by
  let repl := replaceHead H B bs
  have e : LiftLink es ps p (p.flatMap repl) := by
    have localStep (s : List N) : LiftLink es ps [s] (repl s) := by
      cases s with
      | nil => exact Link.refl _ _ _
      | cons x r =>
        have eq : LiftLink es ps [[x]] (image H B bs [[x]]) := by
          apply Link.diff
          exact laws x
        exact eq.right r
    simpa using LiftLink.gather p (fun s => [s]) repl (fun s _ => localStep s)
  apply e.trans;apply LiftLink.formal;intro f
  exact replace_sum H B bs p zero f

theorem image_close (H : Grammar N I) (good : Proper B) (p : Poly N)
    (d : ∀ i ∈ bs, Same ps (deriv H i p)) : LiftLink es ps (image H B bs p) [] := by
  apply LiftLink.close
  intro i hi
  obtain ⟨q,hq,eq⟩ := d i hi
  apply LiftLink.close
  intro l hl
  refine LiftLink.trans (.formal ?_) (.call hq l (good i l hl))
  intro f;simp only [sum_map,eq,inside,List.append_nil]

end Branch.Block

namespace Branch.Block
open Adic
variable {I N A : Type} {G : Grammar N A} {H : Grammar N I}
  {B : I → Poly N} {bs : List I} {ps : List (Poly N)} {p : Poly N}

/-- No assumption of syntactic equality between the two grammars.
Even the equations of the proposed block interpretation are proved
by the same simultaneous guard, via their real-letter derivatives. -/
theorem step_guard [DecidableEq A] (abc : List A) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (hp : Vanish G p)
    (model : Models G H B bs) (good : Proper B)
    (edge : ∀ q ∈ border H B bs G ns abc, Same ps q)
    (next : ∀ i ∈ bs, Same ps (deriv H i p)) :
    LiftLink (equations G abc ns) ps p [] := by
  refine (split H B bs p (hp []) ?_).trans (image_close H good p next)
  intro x
  apply unfold_law G abc all ns full _ (model x)
  intro a ha
  exact edge _ (List.mem_flatMap.mpr ⟨x,full x,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)

def Small (d : Nat) (p : Poly N) := ∀ s ∈ p, s.length ≤ d

theorem norm_small [DecidableEq N] {d : Nat} (hp : Small d p) : Small d (norm p) := by
  induction p with
  | nil => intro s h;contradiction
  | cons s p ih =>
    have k := ih (fun t ht => hp t (by simp [ht]))
    intro t ht
    change t ∈ toggle s (norm p) at ht
    unfold toggle at ht;split at ht
    · exact k t (List.mem_of_mem_erase ht)
    · rcases List.mem_cons.mp ht with rfl|m
      · exact hp _ (by simp)
      · exact k _ m

theorem cardinal {X : Type} [DecidableEq X] (l r : List X)
    (h : l.Nodup) (sub : ∀ t ∈ l, t ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have ht := sub x (by simp)
    have k := ih (r.erase x) b (by
      intro y hy
      have ne : y ≠ x := by intro e;subst y;contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    have len := List.length_erase_of_mem ht
    have pos : 0 < r.length := List.length_pos_of_mem ht
    simp;omega

theorem finite_window (G : Grammar N A) (ns : List N) (full : ∀ x, x ∈ ns) (d : Nat) :
    ∃ ps : List (Poly N), (∀ p ∈ ps, Vanish G p ∧ Small d p) ∧
      ∀ p, Vanish G p → Small d p → Same ps p := by
  classical
  let l := wordsTo ns d
  let rows := (wordsTo l l.length).filter fun p => decide (Vanish G p ∧ Small d p)
  refine ⟨rows,?_,?_⟩
  · intro p hp;exact of_decide_eq_true (List.mem_filter.mp hp).2
  intro p hp hd
  have e : Vanish G (norm p) := by
    intro w;unfold sem;rw [norm_sum];exact hp w
  have sm := norm_small hd
  have sub : ∀ t ∈ norm p, t ∈ l := fun t ht =>
    words_cover ns t d (sm _ ht) (fun x _ => full x)
  refine ⟨norm p,List.mem_filter.mpr ⟨?_,decide_eq_true ⟨e,sm⟩⟩,fun f => (norm_sum p f).symm⟩
  exact words_cover l _ _ (cardinal _ _ (norm_nodup p) sub) sub

/-- A block alphabet and an interpretation can be chosen *after*
seeing the row. The boundary conditions include all equations used
to change interpretations. -/
def Window (G : Grammar N A) (abc : List A) (ns : List N) (d : Nat) :=
  ∀ p, Vanish G p → Small d p →
    ∃ (I : Type) (H : Grammar N I) (B : I → Poly N) (bs : List I),
      Models G H B bs ∧ Proper B ∧
      (∀ q ∈ border H B bs G ns abc, Small d q) ∧
      (∀ i ∈ bs, Vanish G (deriv H i p) ∧ Small d (deriv H i p))

theorem window_guard [DecidableEq A] (abc : List A) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) {d : Nat} (h : Window G abc ns d)
    (hp : Vanish G p) (hd : Small d p) :
    HasGuard (equations G abc ns) (p.map embed) := by
  obtain ⟨ps,ok,mem⟩ := finite_window G ns full d
  let qs := p :: ps
  have belong (q) (v : Vanish G q) (sm : Small d q) : Same qs q := by
    obtain ⟨r,hr,e⟩ := mem q v sm
    exact ⟨r,List.mem_cons_of_mem _ hr,e⟩
  refine ⟨liftRows qs,rfl,Link.done ?_⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have both : Vanish G r ∧ Small d r := by
    rcases List.mem_cons.mp hr with rfl|m
    · exact ⟨hp,hd⟩
    · exact ok _ m
  obtain ⟨I,H,B,bs,model,good,edge,next⟩ := h r both.1 both.2
  exact step_guard abc all ns full both.1 model good
    (fun q hq => belong q (border_valid model ns abc q hq) (edge q hq))
    (fun i hi => belong _ (next i hi).1 (next i hi).2)

theorem window_compression [DecidableEq A] (abc : List A) (nd : abc.Nodup)
    (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ x, x ∈ ns)
    (h : ∀ k, ∃ d, k ≤ d ∧ Window G abc ns d) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  intro closed
  obtain ⟨d,le,win⟩ := h (s.length + t.length)
  have eq := Two.close_to_parity G abc nd all ns full s t closed
  have hp : Vanish G [s,t] := by
    intro w;rw [sem_cons,sem_single,eq];simp [sx]
  apply window_guard abc all ns full win hp
  intro u hu;simp at hu;rcases hu with rfl|rfl <;> omega

end Branch.Block
#print axioms Branch.Block.window_compression
