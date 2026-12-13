import Dickson

/-! Every finite grammar with pairwise commuting symbol series has a
finitely generated parity kernel. One-letter grammars always qualify,
even with arbitrary ambiguity, useless symbols and nonlinear recursion. -/
namespace Branch
open Leading Adic
variable {N A : Type}

def Commutes (G : Grammar N A) := ∀ x y, lit G [x,y] = lit G [y,x]

def swaps (ns : List N) : List (Poly N) :=
  ns.flatMap (fun x => ns.map fun y => [[x,y],[y,x]])

theorem perm_mod (ns : List N) (all : ∀ i, i ∈ ns) {rs : List (Poly N)}
    (sub : ∀ p ∈ swaps ns, p ∈ rs)
    (s t : List N) (h : s.Perm t) : Modulo rs [s] [t] := by
  induction h with
  | nil => exact .refl _ _
  | cons i _ ih => exact ih.renameLeft i
  | swap x y l =>
    have m : Modulo rs [[y,x]] [[x,y]] :=
      Modulo.row (sub _ (List.mem_flatMap.mpr ⟨y,all y,List.mem_map.mpr ⟨x,all x,rfl⟩⟩))
    exact m.surround [] l
  | trans _ _ a b => exact a.trans b

theorem commuting_basis [DecidableEq N] (G : Grammar N A) (ns : List N)
    (all : ∀ i, i ∈ ns) (comm : Commutes G) : FiniteBasis G := by
  refine Leading.finite_basis (swaps ns) ?_ ?_ (respect_counts ns) (coverage ns all G)
  · intro p hp
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    intro w
    rw [sem_cons,sem_single,comm,sx,Bool.xor_self]
  · intro rs sub s t h
    apply perm_mod ns all sub
    exact List.perm_iff_count.mpr (fun i => (equal_counts ns s t).mp h i (all i))

theorem cat_last (x y : Series A) (w : List A) (a : A) :
    cat x y (w ++ [a]) =
      (cat x (fun t => y (t ++ [a])) w ^^ (x (w ++ [a]) && y [])) := by
  induction w generalizing x with
  | nil => simp [cat,dx]
  | cons b w ih => rw [List.cons_append,cat,ih,cat,Bool.xor_assoc];rfl

theorem unary_rotate [Subsingleton A] (a : A) (w : List A) : a::w = w ++ [a] := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [Subsingleton.elim b a,List.cons_append];exact congrArg (a :: ·) ih

theorem unary_cat [Subsingleton A] (x y : Series A) : cat x y = cat y x := by
  funext w
  induction w generalizing x y with
  | nil => simp [cat,Bool.and_comm]
  | cons a w ih =>
    have e : dx a x = fun t => x (t ++ [a]) := by
      funext t;rw [dx,unary_rotate]
    rw [cat,ih,e,unary_rotate,cat_last y x,Bool.xor_comm,Bool.and_comm]

theorem unary_commutes [Subsingleton A] (G : Grammar N A) : Commutes G := by
  intro x y
  exact (lit_cat G [x] [y]).trans ((unary_cat _ _).trans (lit_cat G [y] [x]).symm)

theorem unary_basis [DecidableEq N] [Subsingleton A] (G : Grammar N A)
    (ns : List N) (all : ∀ i, i ∈ ns) : FiniteBasis G :=
  commuting_basis G ns all (unary_commutes G)

theorem compress_basis_parity [DecidableEq N] [DecidableEq A]
    (G : Grammar N A) (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns) (s t : List N) (basis : FiniteBasis G) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  intro h
  have vanish := (kernel_closure _ _ (literal G) abc nd letters _ (cover ns abc all letters)
    [embed s,embed t]).mpr h
  have eq (w : List A) : run G s w = run G t w := by
    have z := vanish w
    simp only [sem,sum,run_parity,preserves,Bool.xor_false] at z
    rw [run_parity,run_parity]
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ z
  obtain ⟨c,ok⟩ := from_basis G s t abc basis eq
  exact from_derivatives G abc letters ns all s t c ok

theorem unary_compression [DecidableEq N] [DecidableEq A] [Subsingleton A]
    (G : Grammar N A) (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (all : ∀ i, i ∈ ns) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] :=
  compress_basis_parity G abc nd letters ns all s t (unary_basis G ns all)

end Branch
#print axioms Branch.commuting_basis
#print axioms Branch.unary_compression
