import Pieces

namespace Branch.Factor
open Series
variable {I N A : Type} {R : I → Poly N} {G : Grammar N A}
    {rs : List (Poly N)}

def Divides (G : Grammar N A) (R : I → Poly N) (i j : I) (s : List I) :=
  sem G (times (R i) (stack R s)) = sem G (R j)

/-- One row for each dead factor and one representative quotient per
ordered pair that admits a quotient. -/
structure Covers (G : Grammar N A) (R : I → Poly N) (rs : List (Poly N)) : Prop where
  zero : ∀ i, ¬ Live (sem G (R i)) → Modulo rs (R i) []
  div : ∀ i j, (∃ s, Divides G R i j s) →
    ∃ s, Divides G R i j s ∧ Modulo rs (times (R i) (stack R s)) (R j)

def Identity (G : Grammar N A) (R : I → Poly N) (r : Poly N) :=
  ∃ p q, Chunk R p ∧ Chunk R q ∧ sem G p = sem G q ∧ r = p ++ q

theorem singleton (R : I → Poly N) (i : I) : Chunk R (R i) :=
  .inr ⟨[i],(stack_one R i).symm⟩

theorem finite_rows (G : Grammar N A) (R : I → Poly N) (is : List I)
    (all : ∀ i, i ∈ is) :
    ∃ rs, Covers G R rs ∧ (∀ p ∈ rs, Identity G R p) ∧
      rs.length = is.length + is.length * is.length := by
  classical
  let z := fun i => if Live (sem G (R i)) then [] else R i
  let d := fun i j => if h : ∃ s, Divides G R i j s then
      times (R i) (stack R (Classical.choose h)) ++ R j else []
  let rs := is.map z ++ is.flatMap (fun i => is.map (d i))
  have empty : Identity G R [] := ⟨[],[],.inl rfl,.inl rfl,rfl,rfl⟩
  refine ⟨rs,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    apply Modulo.row
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,all i,by simp [z,hi]⟩
  · intro i j h
    refine ⟨_,Classical.choose_spec h,Modulo.row ?_⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,all i,List.mem_map.mpr ⟨j,all j,by simp [d,h]⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      unfold z;split
      · exact empty
      · rename_i hi
        exact ⟨R i,[],singleton R i,.inl rfl,dead hi,(List.append_nil _).symm⟩
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      unfold d;split
      · rename_i hij
        exact ⟨_,_,(singleton R i).append _,singleton R j,Classical.choose_spec hij,rfl⟩
      · exact empty
  · have len (l : List I) : (l.flatMap fun i => is.map (d i)).length = l.length * is.length := by
      induction l with
      | nil => simp
      | cons i l ih => simp [ih,Nat.add_mul,Nat.add_comm]
    rw [show rs = _ from rfl,List.length_append,List.length_map,len]

theorem dead_product (cov : Covers G R rs) (s : List I)
    (h : ¬ Live (sem G (stack R s))) : Modulo rs (stack R s) [] := by
  induction s with
  | nil => exact False.elim (h ⟨[],rfl⟩)
  | cons i s ih =>
    rw [sem_stack] at h
    rw [stack]
    by_cases e : Live (sem G (R i))
    · have hr := ih (fun k => h (e.mul k))
      have u := hr.mulL (R i)
      rw [zeroR] at u;exact u
    · exact (cov.zero i e).mulR _

theorem dead_chunk (cov : Covers G R rs) (p : Poly N) (hp : Chunk R p)
    (h : ¬ Live (sem G p)) : Modulo rs p [] := by
  rcases hp with rfl|⟨s,rfl⟩
  · exact .refl _ _
  · exact dead_product cov s h

/-- A quotient seen by following a word need not be the chosen one.
Right cancellation verifies the new quotient. Left cancellation then
shows that substituting the chosen representative preserves the tails. -/
theorem orient (pos : Proper R) (cov : Covers G R rs)
    (i j : I) (u v : List I)
    (e : sem G (stack R (i::u)) = sem G (stack R (j::v)))
    (w : List A) (hw : sem G (stack R (i::u)) w = true)
    (d : ∃ s, sem G (stack R u) = sem G (times (stack R s) (stack R v)))
    (ih : ∀ x y : List I, sem G (stack R x) = sem G (stack R y) →
      ∀ t : List A, t.length < w.length → sem G (stack R x) t = true →
        Modulo rs (stack R x) (stack R y)) :
    Modulo rs (stack R (i::u)) (stack R (j::v)) := by
  have hv := hw
  rw [e,sem_stack] at hv
  rw [sem_stack] at hw
  have vi := liveL (show Live _ from ⟨w,hw⟩)
  have vv := liveR (show Live _ from ⟨w,hv⟩)
  obtain ⟨t,ht,hit⟩ := shorter hw (pos i)
  obtain ⟨s,hs⟩ := d
  have quotient : Divides G R i j s := by
    apply cancelR vv
    rw [← sem_times,times_assoc,sem_times G (R i),← hs,← sem_stack,e,sem_stack]
  obtain ⟨z,hz,mod⟩ := cov.div i j ⟨s,quotient⟩
  have tails : sem G (stack R u) = sem G (stack R (z++v)) := by
    apply cancelL vi
    rw [← sem_stack,e,stack_append,← sem_times,← times_assoc,sem_times,hz,sem_stack]
  have reduce := ih _ _ tails t ht hit
  rw [stack_append] at reduce
  rw [stack,stack]
  have use := mod.mulR (stack R v)
  rw [times_assoc] at use
  exact (reduce.mulL _).trans use

theorem live_products (pos : Proper R) (sp : Splits G R) (cov : Covers G R rs)
    (u v : List I) (e : sem G (stack R u) = sem G (stack R v))
    (w : List A) (hw : sem G (stack R u) w = true) :
    Modulo rs (stack R u) (stack R v) := by
  suffices aux : ∀ n, ∀ u v : List I, sem G (stack R u) = sem G (stack R v) →
      ∀ w : List A, w.length = n → sem G (stack R u) w = true →
      Modulo rs (stack R u) (stack R v) from aux _ _ _ e w rfl hw
  clear e hw u v w
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v e w len hw
    subst n
    cases u with
    | nil =>
      cases v with
      | nil => exact .refl _ _
      | cons j v =>
        have h := congrFun e []
        rw [sem_stack,cat,show sem G (R j) [] = false from pos j,Bool.false_and] at h
        contradiction
    | cons i u =>
      cases v with
      | nil =>
        have h := congrFun e []
        rw [sem_stack,cat,show sem G (R i) [] = false from pos i,Bool.false_and] at h
        contradiction
      | cons j v =>
        have go := expose pos sp (R i) (R j) (stack R u) (stack R v)
          (singleton R i) (singleton R j) e w hw
        rcases go with d|d
        · exact orient pos cov i j u v e w hw d (fun x y ex t lt ht => ih _ lt x y ex t rfl ht)
        · rw [e] at hw
          exact (orient pos cov j i v u e.symm w hw d
            (fun x y ex t lt ht => ih _ lt x y ex t rfl ht)).symm

theorem complete (pos : Proper R) (sp : Splits G R) (cov : Covers G R rs)
    (p q : Poly N) (hp : Chunk R p) (hq : Chunk R q) (e : sem G p = sem G q) :
    Modulo rs p q := by
  by_cases live : Live (sem G p)
  · obtain ⟨w,hw⟩ := live
    have hq' := hw;rw [e] at hq'
    rcases hp with rfl|⟨s,rfl⟩
    · contradiction
    rcases hq with rfl|⟨t,rfl⟩
    · contradiction
    exact live_products pos sp cov s t e w hw
  · exact (dead_chunk cov p hp live).trans (dead_chunk cov q hq (by rwa [← e])).symm
end Branch.Factor
#print axioms Branch.Factor.complete
