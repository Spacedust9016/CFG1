import FreePair
/-! A grammar of any size whose symbol series are polynomials in two
proper stack polynomials has a finitely generated kernel. The representing
polynomials are used only in the proof. -/
namespace Branch.Two
open Series
variable {N A : Type}

theorem sem_as_eval (G : Grammar N A) (R : Bool → Poly N) (p : Poly Bool) :
    sem G (subst R p) = eval (fun i => sem G (R i)) p := by
  have each (s : List Bool) : sem G (stack R s) = word (fun i => sem G (R i)) s := by
    induction s with
    | nil => rw [stack,sem_single];funext w;cases w <;> rfl
    | cons i s ih => rw [sem_stack,word,ih]
  funext w;rw [sem_sub];simp only [each];rfl

theorem sub_single (R : Bool → Poly N) (s : List Bool) :
    subst R [s] = stack R s := by simp [subst]

theorem commuting_word (x : Bool → Series A)
    (comm : cat (x false) (x true) = cat (x true) (x false))
    (u v : List Bool) : cat (word x u) (word x v) = cat (word x v) (word x u) := by
  have hh (i j : Bool) : cat (x i) (x j) = cat (x j) (x i) := by
    cases i <;> cases j
    · rfl
    · exact comm
    · exact comm.symm
    · rfl
  have head (i : Bool) : cat (x i) (word x v) = cat (word x v) (x i) := by
    induction v with
    | nil => rw [word,one_left,one_right]
    | cons j v ih => rw [word,← assoc,hh,assoc,ih,assoc]
  induction u with
  | nil => rw [word,one_left,one_right]
  | cons i u ih => rw [word,assoc,ih,← assoc,head,assoc]

theorem commuting_eval (x : Bool → Series A)
    (comm : cat (x false) (x true) = cat (x true) (x false))
    (p q : Poly Bool) : cat (eval x p) (eval x q) = cat (eval x q) (eval x p) := by
  have prefixComm (s : List Bool) : cat (word x s) (eval x q) = cat (eval x q) (word x s) := by
    induction q with
    | nil => rw [eval_nil];unfold Z;rw [cat_zero,cat_rzero]
    | cons t q ih => rw [eval_cons,cat_right,cat_left,ih,commuting_word x comm s t]
  induction p with
  | nil => rw [eval_nil];unfold Z;rw [cat_zero,cat_rzero]
  | cons s p ih => rw [eval_cons,cat_left,cat_right,ih,prefixComm]

theorem sub_mul (R : Bool → Poly N) (p q : Poly Bool) (f : List N → Bool) :
    sum (subst R (times p q)) f = sum (times (subst R p) (subst R q)) f := by
  simp only [subst,sum_bind,sum_times,stack_append]
  apply sum_congr; intro s _
  rw [swap_sum]

theorem expand_stack {rs : List (Poly N)} (R : Bool → Poly N) (S : N → Poly Bool)
    (rows : ∀ i, Modulo rs [[i]] (subst R (S i))) (s : List N) :
    Modulo rs [s] (subst R (stack S s)) := by
  induction s with
  | nil => rw [stack,sub_single,stack];exact .refl _ _
  | cons i s ih =>
    rw [stack]
    have e := ((rows i).mulR [s]).trans (ih.mulL (subst R (S i)))
    exact e.trans (.formal (fun f => (sub_mul R _ _ f).symm))

/-- Both generators must themselves be expressible inside the grammar.
Merely embedding the grammar into a larger algebra would not suffice. -/
def Generated (G : Grammar N A) :=
  ∃ R : Bool → Poly N, (∀ i, nullable (R i) = false) ∧
    ∃ S : N → Poly Bool, ∀ j, sem G (subst R (S j)) = lit G [j]

theorem basis [DecidableEq N] (G : Grammar N A) (ns : List N) (all : ∀ j, j ∈ ns)
    (h : Generated G) : FiniteBasis G := by
  classical
  obtain ⟨R,pos,S,hS⟩ := h
  let x := fun i => sem G (R i)
  by_cases cm : cat (x false) (x true) = cat (x true) (x false)
  · apply commuting_basis G ns all
    intro i j
    have eq (i : N) : lit G [i] = eval x (S i) := (hS i).symm.trans (sem_as_eval G R _)
    exact (lit_cat G [i] [j]).trans ((by rw [eq,eq,commuting_eval x cm] :
      cat (lit G [i]) (lit G [j]) = cat (lit G [j]) (lit G [i])).trans (lit_cat G [j] [i]).symm)
  have ex : ∃ w, Clash x w := by
    apply Classical.byContradiction;intro no
    exact cm (funext (fun w => Classical.byContradiction (fun e => no ⟨w,e⟩)))
  obtain ⟨w,hw⟩ := ex
  have free := free_of_clash x pos w hw
  let rows := ns.map (fun i => [i] :: subst R (S i))
  have valid : ∀ r ∈ rows, Vanish G r := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    intro v;rw [sem_cons,hS,sx,Bool.xor_self]
  have rep (i : N) : Modulo rows [[i]] (subst R (S i)) :=
    Modulo.row (List.mem_map.mpr ⟨i,all i,rfl⟩)
  let reduce := fun p => subst R (subst S p)
  have reduction (p : Poly N) : Modulo rows p (reduce p) := by
    unfold reduce subst
    rw [List.flatMap_assoc]
    exact Modulo.bind p _ (fun s _ => expand_stack R S rep s)
  refine basis_of_reduce G rows valid reduce reduction ?_
  intro p zero f
  have e : eval x (subst S p) = Z := (sem_as_eval G R _).symm.trans (funext zero)
  unfold reduce subst
  rw [sum_bind]
  exact free _ e _

end Branch.Two
#print axioms Branch.Two.basis
