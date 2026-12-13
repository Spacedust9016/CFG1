import Block

/-! A sufficient test for separating competing products. No pairwise
disjointness, restriction on support lengths or choice of grammar
productions is assumed. Only the words used as probes need to be
free of earlier successful prefixes. -/
namespace Branch.Block
open Adic Series
variable {I N A : Type} {G : Grammar N A} {H : Grammar N I}
  {B : I → Poly N} {bs : List I} {p : Poly N}

def Clear (x : Series A) (w : List A) :=
  ∀ u v, v ≠ [] → w = u ++ v → x u = false

/-- Detect each nonzero column combination on a word with no
earlier hit. Later extensions of the test word are unrestricted. -/
def Separates (x : I → Series A) (bs : List I) :=
  ∀ c : I → Bool, (∃ i ∈ bs, c i = true) →
    ∃ w, (∀ i ∈ bs, Clear (x i) w) ∧ sum bs (fun i => x i w && c i) = true

def Independent (x : I → Series A) (bs : List I) :=
  ∀ f : I → Series A, (∀ w, sum bs (fun i => cat (x i) (f i) w) = false) →
    ∀ i ∈ bs, ∀ t, f i t = false

theorem sample (x f : Series A) (w t : List A)
    (h : Clear x w) (earlyF : ∀ u : List A, u.length < t.length → f u = false) :
    cat x f (w++t) = (x w && f t) := by
  induction w generalizing x with
  | nil =>
    cases t with
    | nil => rfl
    | cons a t =>
      rw [List.nil_append,cat,early _ f t (by intro u le;exact earlyF _ (by simp;omega)),
        Bool.xor_false]
  | cons a w ih =>
    rw [List.cons_append,cat,h [] (a::w) (by simp) rfl,Bool.false_and,Bool.false_xor]
    exact ih _ (fun u v ne e => h (a::u) v ne (by simp [e]))

theorem independent {x : I → Series A} (sep : Separates x bs) : Independent x bs := by
  intro f eq j hj t
  suffices aux : ∀ n, ∀ u : List A, u.length = n → ∀ i ∈ bs, f i u = false from
    aux _ _ rfl j hj
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v len i hi
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨w,clear,hit⟩ := sep (fun k => f k v) ⟨i,hi,yes⟩
    have obs := eq (w++v)
    rw [sum_congr _ _ (fun k => x k w && f k v) (fun k hk =>
      sample _ _ _ _ (clear k hk) (fun u lt => ih _ (by omega) u rfl k hk)),hit] at obs
    contradiction

theorem vanish_image (model : Models G H B bs) (hp : Vanish G p) :
    Vanish G (image H B bs p) := by
  intro w
  unfold sem
  rw [← replace_sum H B bs p (hp []),sum_bind]
  refine (sum_congr p _ (fun s => run G s w) ?_).trans (hp w)
  intro s _
  cases s with
  | nil => simp [replaceHead,sum]
  | cons x r =>
    have h := vanish_suffix G _ (model x) r w
    simp only [Eval,law,sum,List.singleton_append] at h
    simp only [replaceHead,inside,sum_map,List.nil_append]
    exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ h

theorem reflect (model : Models G H B bs)
    (ind : Independent (fun i => sem G (B i)) bs) (hp : Vanish G p) :
    ∀ i ∈ bs, Vanish G (deriv H i p) := by
  apply ind (fun i => sem G (deriv H i p))
  intro w
  have eq := vanish_image model hp w
  unfold sem image at eq
  rw [sum_bind] at eq
  simp only [← sem_times]
  exact eq

/-- The block machine may have cycles and arbitrarily many competing
alternatives on each block. A step replaces the head by at most one
state. This bound concerns H alone. -/
def Linear (H : Grammar N I) (bs : List I) :=
  ∀ i ∈ bs, ∀ x, Small 1 (H x i)

theorem no_growth (lin : Linear H bs) {d : Nat} (h : Small d p) (i : I) (hi : i ∈ bs) :
    Small d (deriv H i p) := by
  intro t ht
  obtain ⟨s,hs,hst⟩ := List.mem_flatMap.mp ht
  cases s with
  | nil => contradiction
  | cons x r =>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hst
    have le := lin i hi x q hq
    have k := h _ hs
    simp only [List.length_append,List.length_cons] at *;omega

theorem linear_window (model : Models G H B bs) (good : Proper B)
    (ind : Independent (fun i => sem G (B i)) bs) (lin : Linear H bs)
    (abc : List A) (ns : List N) (k : Nat) :
    ∃ d, k ≤ d ∧ Window G abc ns d := by
  obtain ⟨m,hm⟩ := Expose.bound (border H B bs G ns abc).flatten List.length
  refine ⟨k+m,by omega,?_⟩
  intro p hp le
  refine ⟨I,H,B,bs,model,good,?_,fun i hi =>
    ⟨reflect model ind hp i hi,no_growth lin le i hi⟩⟩
  intro q hq s hs
  have lt := hm s (List.mem_flatten.mpr ⟨q,hq,hs⟩)
  omega

theorem compress [DecidableEq A] (abc : List A) (nd : abc.Nodup)
    (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ x, x ∈ ns)
    (model : Models G H B bs) (good : Proper B)
    (sep : Separates (fun i => sem G (B i)) bs) (lin : Linear H bs) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] :=
  window_compression abc nd all ns full
    (linear_window model good (independent sep) lin abc ns) s t

end Branch.Block
#print axioms Branch.Block.independent
#print axioms Branch.Block.compress
