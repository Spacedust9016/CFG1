import Interpolate

/-! Consequences for a grammar given directly by its productions.
The number of nonterminals, the number of alternatives for one
letter, and the common push length for each letter are arbitrary. -/
namespace Branch.Block
open Adic
variable {N A : Type} {G : Grammar N A}

theorem hit {X : Type} {xs : List X} {f : X → Bool} (h : sum xs f = true) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases e : f x with
    | true => exact ⟨x,by simp,e⟩
    | false =>
      rw [sum,e,Bool.false_xor] at h
      obtain ⟨y,hy,k⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ hy,k⟩

def PrefixFree (G : Grammar N A) :=
  ∀ x w, run G [x] w = true → Visible G w

theorem prefix_detect (h : PrefixFree G) : Detect G := by
  classical
  intro p atoms live
  obtain ⟨w,e⟩ : ∃ w, sem G p w = true := by
    apply Classical.byContradiction;intro none
    exact live (fun u => Bool.eq_false_iff.mpr (fun a => none ⟨u,a⟩))
  obtain ⟨s,hs,k⟩ := hit (show sum p (fun s => run G s w) = true from e)
  obtain ⟨x,rfl⟩ := atoms s hs
  exact ⟨w,h x w k,e⟩

def Synchronous (G : Grammar N A) :=
  ∀ a x y, ∀ s ∈ G x a, ∀ t ∈ G y a, s.length = t.length

theorem lockstep (h : Synchronous G) (w v : List A) (ne : v ≠ [])
    (s t : List N) (len : s.length = t.length)
    (yes : run G s w = true) : run G t (w++v) = false := by
  induction w generalizing s t with
  | nil =>
    cases s with
    | cons x s => contradiction
    | nil =>
      have z : t = [] := by simpa using len.symm
      subst t;cases v with
      | nil => contradiction
      | cons a v => rfl
  | cons a w ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      cases t with
      | nil => simp at len
      | cons y t =>
        simp only [run,step,sum_map,List.cons_append] at yes ⊢
        obtain ⟨r,hr,e⟩ := hit yes
        apply Bool.eq_false_iff.mpr
        intro no
        obtain ⟨q,hq,d⟩ := hit no
        have l : (r++s).length = (q++t).length := by
          rw [List.length_append,List.length_append,h a x y r hr q hq]
          simp at len;rw [len]
        exact Bool.false_ne_true ((ih _ _ l e).symm.trans d)

theorem synchronous_prefix (h : Synchronous G) : PrefixFree G := by
  intro x w hx y u v ne e
  subst w
  exact Bool.eq_false_iff.mpr fun hy =>
    Bool.false_ne_true ((lockstep h u v ne [y] [x] rfl hy).symm.trans hx)

/-- Any failure of compression must have a hidden, nonzero XOR
of symbols. Every word in its support extends a shorter word from
some single symbol. The shorter symbol may depend on the word. -/
theorem obstruction [DecidableEq A] (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (s t : List N)
    (bad : ¬ Compressible (equations G abc ns) [embed s,embed t]) :
    ∃ p, Atoms p ∧ ¬Vanish G p ∧
      ∀ w, sem G p w = true → ∃ x u v, v ≠ [] ∧ w = u++v ∧ run G [x] u = true := by
  classical
  have no : ¬ Detect G := fun h => bad (detect_compression abc nd all ns full h s t)
  apply Classical.byContradiction;intro none
  apply no
  intro p atoms live
  apply Classical.byContradiction;intro unseen
  apply none;refine ⟨p,atoms,live,?_⟩
  intro w hw
  apply Classical.byContradiction;intro missing
  apply unseen;refine ⟨w,?_,hw⟩
  intro x u v ne e
  exact Bool.eq_false_iff.mpr (fun hit => missing ⟨x,u,v,ne,e,hit⟩)

theorem synchronous_compression [DecidableEq A] (abc : List A) (nd : abc.Nodup)
    (all : ∀ a, a ∈ abc) (ns : List N) (full : ∀ x, x ∈ ns)
    (h : Synchronous G) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] :=
  detect_compression abc nd all ns full (prefix_detect (synchronous_prefix h)) s t

def decideSynchronous [DecidableEq A] [DecidableEq N] (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (h : Synchronous G)
    (s t : List N) (hs : Unique G s) (ht : Unique G t) :
    Decidable (∀ w, Language G s w ↔ Language G t w) :=
  decideGuard G abc nd all ns full s t hs ht (synchronous_compression abc nd all ns full h s t)

end Branch.Block
#print axioms Branch.Block.obstruction
#print axioms Branch.Block.synchronous_compression
#print axioms Branch.Block.decideSynchronous
