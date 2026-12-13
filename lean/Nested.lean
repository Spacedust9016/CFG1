import Std

/-! A finite decision procedure for stack computations with a finite
    algebra of balanced summaries. Input words need not be balanced. -/
namespace Nested
inductive Letter (A : Type)
  | push | pop | sym (a : A)
  deriving DecidableEq, Repr

structure Algebra (A Q : Type) where
  one : Q
  mul : Q → Q → Q
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  lid : ∀ x, mul one x = x
  rid : ∀ x, mul x one = x
  wrap : Q → Q
  left : Q
  right : Q
  lit : A → Q
  accept : Q → Bool

variable {A Q : Type}
abbrev Config (Q : Type) := Q × List Q
namespace Algebra
variable (g : Algebra A Q)

def appendBlock (x : Config Q) (b : Q) : Config Q :=
  match x with
  | (p,[]) => (g.mul p b,[])
  | (p,t::ts) => (p,g.mul t b :: ts)

def finish (x : Config Q) : Q :=
  match x with
  | (p,[]) => p
  | (p,u::us) => g.mul (g.mul (finish (p,us)) g.left) u
termination_by x.2.length

def read (x : Config Q) : Letter A → Config Q
  | .push => (x.1,g.one::x.2)
  | .pop => match x with
    | (p,[]) => (g.mul p g.right,[])
    | (p,t::ts) => g.appendBlock (p,ts) (g.wrap t)
  | .sym a => (g.mul (g.finish x) (g.lit a),[])

def run (x : Config Q) (w : List (Letter A)) := w.foldl g.read x

def eval (w : List (Letter A)) := g.finish (g.run (g.one,[]) w)

theorem runApp (x : Config Q) (u v : List (Letter A)) :
    g.run x (u ++ v) = g.run (g.run x u) v := List.foldl_append

theorem finish_append (x : Config Q) (b : Q) :
    g.finish (g.appendBlock x b) = g.mul (g.finish x) b := by
  obtain ⟨p,l⟩ := x
  cases l <;> simp [appendBlock,finish,g.assoc]

theorem finish_push (x : Config Q) :
    g.finish (g.read x .push) = g.mul (g.finish x) g.left := by
  rw [read,finish,g.rid]

theorem append_pair (x : Config Q) (a b : Q) :
    g.appendBlock (g.appendBlock x a) b = g.appendBlock x (g.mul a b) := by
  obtain ⟨p,l⟩ := x
  cases l <;> simp [appendBlock,g.assoc]

inductive Kind | block | outer | out deriving DecidableEq, Repr
abbrev Node (Q : Type) := Kind × Q

/-- The intended meaning of the three kinds. Block words can be inserted
    at any current stack depth. Outer words leave the stack empty. -/
def Real : Node Q → Prop
  | (.block,b) => ∃ w, ∀ x, g.run x w = g.appendBlock x b
  | (.outer,p) => ∃ w, g.run (g.one,[]) w = (p,[])
  | (.out,y) => ∃ w, g.eval w = y

theorem emptyBlock : g.Real (.block,g.one) := by
  refine ⟨[],?_⟩
  rintro ⟨p,l⟩; cases l <;> simp [run,appendBlock,g.rid]

theorem nested {p q} (a : g.Real (.block,p)) (b : g.Real (.block,q)) :
    g.Real (.block,g.mul p (g.wrap q)) := by
  obtain ⟨w,hw⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨w ++ [.push] ++ v ++ [.pop],?_⟩
  intro x
  rw [g.runApp,g.runApp,g.runApp,hw,hv]
  change g.read (g.appendBlock (g.read (g.appendBlock x p) .push) q) .pop = _
  simp only [read,appendBlock,g.lid]
  exact g.append_pair x p (g.wrap q)

theorem outerRet {p} (a : g.Real (.outer,p)) : g.Real (.outer,g.mul p g.right) := by
  obtain ⟨w,e⟩ := a
  exact ⟨w ++ [.pop],by rw [g.runApp,e];rfl⟩

theorem outerBlock {p q} (a : g.Real (.outer,p)) (b : g.Real (.block,q)) :
    g.Real (.outer,g.mul p q) := by
  obtain ⟨w,e⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨w ++ v,by rw [g.runApp,e,hv];rfl⟩

theorem outerOut {p} (a : g.Real (.outer,p)) : g.Real (.out,p) := by
  obtain ⟨w,e⟩ := a
  exact ⟨w,by rw [eval,e,finish]⟩

theorem outSym {p} (a : g.Real (.out,p)) (c : A) :
    g.Real (.outer,g.mul p (g.lit c)) := by
  obtain ⟨w,e⟩ := a
  exact ⟨w ++ [.sym c],by rw [g.runApp,← e];rfl⟩

theorem outPush {p} (a : g.Real (.out,p)) : g.Real (.out,g.mul p g.left) := by
  obtain ⟨w,e⟩ := a
  refine ⟨w ++ [.push],?_⟩
  rw [eval,g.runApp,← e]
  exact g.finish_push _

theorem outBlock {p q} (a : g.Real (.out,p)) (b : g.Real (.block,q)) :
    g.Real (.out,g.mul p q) := by
  obtain ⟨w,e⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨w ++ v,?_⟩
  rw [eval,g.runApp,hv,g.finish_append,← e];rfl

structure Closed (P : Node Q → Prop) : Prop where
  empty : P (.block,g.one)
  start : P (.outer,g.one)
  nest : ∀ p q, P (.block,p) → P (.block,q) → P (.block,g.mul p (g.wrap q))
  ret : ∀ p, P (.outer,p) → P (.outer,g.mul p g.right)
  base : ∀ p q, P (.outer,p) → P (.block,q) → P (.outer,g.mul p q)
  promote : ∀ p, P (.outer,p) → P (.out,p)
  reset : ∀ p c, P (.out,p) → P (.outer,g.mul p (g.lit c))
  call : ∀ p, P (.out,p) → P (.out,g.mul p g.left)
  tail : ∀ p q, P (.out,p) → P (.block,q) → P (.out,g.mul p q)

theorem realClosed : g.Closed g.Real :=
  ⟨g.emptyBlock,⟨[],rfl⟩,fun _ _ => g.nested,fun _ => g.outerRet,fun _ _ => g.outerBlock,
    fun _ => g.outerOut,fun _ c a => g.outSym a c,fun _ => g.outPush,fun _ _ => g.outBlock⟩

def Valid (P : Node Q → Prop) (x : Config Q) :=
  P (.outer,x.1) ∧ ∀ q ∈ x.2, P (.block,q)

theorem validOut {P} (h : g.Closed P) (x : Config Q) (e : Valid P x) :
    P (.out,g.finish x) := by
  obtain ⟨p,l⟩ := x
  induction l with
  | nil => rw [finish]; exact h.promote p e.1
  | cons q l ih =>
    rw [finish]
    exact h.tail _ _ (h.call _ (ih ⟨e.1,fun t ht => e.2 t (List.mem_cons_of_mem _ ht)⟩))
      (e.2 _ (by simp))

theorem validRead {P} (h : g.Closed P) (x : Config Q) (e : Valid P x) (a : Letter A) :
    Valid P (g.read x a) := by
  cases a with
  | push =>
    refine ⟨e.1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact h.empty
    · exact e.2 q hm
  | sym a => exact ⟨h.reset _ _ (g.validOut h x e),by simp [read]⟩
  | pop =>
    obtain ⟨p,l⟩ := x
    cases l with
    | nil => exact ⟨h.ret p e.1,by simp [read]⟩
    | cons t ts =>
      have ht := e.2 t (by simp)
      cases ts with
      | nil =>
        have hw := h.nest g.one t h.empty ht
        rw [g.lid] at hw
        exact ⟨h.base _ _ e.1 hw,by simp [read,appendBlock]⟩
      | cons u us =>
        refine ⟨e.1,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hm
        · exact h.nest u t (e.2 _ (by simp)) ht
        · exact e.2 _ (by simp [hm])

theorem closedOut {P} (h : g.Closed P) (w : List (Letter A)) : P (.out,g.eval w) := by
  have walk (x : Config Q) (hx : Valid P x) (v : List (Letter A)) :
      Valid P (g.run x v) := by
    induction v generalizing x with
    | nil => exact hx
    | cons a v ih => exact ih _ (g.validRead h x hx a)
  exact g.validOut h _ (walk _ ⟨h.start,by simp⟩ w)

def blocks (l : List (Node Q)) :=
  l.flatMap (fun | (.block,b) => [b] | _ => [])

theorem in_blocks (l : List (Node Q)) (b : Q) : b ∈ blocks l ↔ (.block,b) ∈ l := by
  induction l with
  | nil => simp [blocks]
  | cons t l ih =>
    obtain ⟨k,p⟩ := t
    unfold blocks at *
    cases k <;> simp [ih]

def expand (abc : List A) (l : List (Node Q)) (t : Node Q) : List (Node Q) :=
  match t with
  | (.block,b) => (blocks l).map fun c => (.block,g.mul b (g.wrap c))
  | (.outer,p) => (.outer,g.mul p g.right) :: (.out,p) ::
      (blocks l).map fun c => (.outer,g.mul p c)
  | (.out,p) => (.out,g.mul p g.left) ::
      ((blocks l).map (fun c => (.out,g.mul p c)) ++
       abc.map (fun a => (.outer,g.mul p (g.lit a))))

def next (abc : List A) (l : List (Node Q)) : List (Node Q) :=
  (.block,g.one) :: (.outer,g.one) :: l.flatMap (g.expand abc l)

theorem preserve (abc : List A) (l : List (Node Q)) (h : ∀ t ∈ l, g.Real t)
    (t : Node Q) (ht : t ∈ g.next abc l) : g.Real t := by
  simp only [next,List.mem_cons,List.mem_flatMap] at ht
  rcases ht with rfl|rfl|⟨⟨k,p⟩,hp,e⟩
  · exact g.emptyBlock
  · exact ⟨[],rfl⟩
  have ep := h _ hp
  cases k <;> simp only [expand,List.mem_map,in_blocks,List.mem_cons,List.mem_append] at e
  · obtain ⟨q,hq,rfl⟩ := e
    exact g.nested ep (h _ hq)
  · rcases e with rfl|rfl|⟨q,hq,rfl⟩
    · exact g.outerRet ep
    · exact g.outerOut ep
    · exact g.outerBlock ep (h _ hq)
  · rcases e with rfl|⟨q,hq,rfl⟩|⟨a,_,rfl⟩
    · exact g.outPush ep
    · exact g.outBlock ep (h _ hq)
    · exact g.outSym ep a

theorem stable (abc : List A) (full : ∀ a, a ∈ abc) (l : List (Node Q))
    (e : ∀ t ∈ g.next abc l, t ∈ l) : g.Closed (fun t => t ∈ l) := by
  have add (s t : Node Q) (hs : s ∈ l) (ht : t ∈ g.expand abc l s) : t ∈ l :=
    e _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hs,ht⟩)))
  constructor
  · exact e _ (by simp [next])
  · exact e _ (by simp [next])
  · intro p q hp hq
    exact add _ _ hp (List.mem_map.mpr ⟨q,(in_blocks _ _).mpr hq,rfl⟩)
  · intro p hp;exact add _ _ hp (by simp [expand])
  · intro p q hp hq
    apply add _ _ hp
    simp only [expand,List.mem_cons,List.mem_map,in_blocks]
    exact Or.inr (Or.inr ⟨_,hq,rfl⟩)
  · intro p hp;exact add _ _ hp (by simp [expand])
  · intro p c hp
    apply add _ _ hp
    simp only [expand,List.mem_cons,List.mem_map,List.mem_append]
    exact Or.inr (Or.inr ⟨c,full _,rfl⟩)
  · intro p hp;exact add _ _ hp (by simp [expand])
  · intro p q hp hq
    apply add _ _ hp
    simp only [expand,List.mem_cons,List.mem_map,in_blocks,List.mem_append]
    exact Or.inr (Or.inl ⟨_,hq,rfl⟩)

variable [DecidableEq Q]

structure Table where
  data : List (Node Q)
  real : ∀ t ∈ data, g.Real t
  closed : g.Closed (fun t => t ∈ data)

def build (abc : List A) (full : ∀ a, a ∈ abc)
    (l rest : List (Node Q)) (real : ∀ t ∈ l, g.Real t)
    (total : ∀ t, t ∉ l → t ∈ rest) : g.Table :=
  match eq : (g.next abc l).find? (fun t => decide (t ∉ l)) with
  | none => ⟨l,real,g.stable abc full l (by
      intro t ht
      have := List.find?_eq_none.mp eq t ht
      simpa using this)⟩
  | some t =>
    have new : t ∉ l := by have e := List.find?_some eq; simpa using e
    have r := g.preserve abc l real t (List.mem_of_find?_eq_some eq)
    build abc full (t::l) (rest.erase t) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact r
      · exact real v h) (by
      intro v hv
      simp at hv
      exact (List.mem_erase_of_ne hv.1).mpr (total v hv.2))
termination_by rest.length
decreasing_by
  have h := total t new
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

def saturate (abc : List A) (full : ∀ a, a ∈ abc)
    (qs : List Q) (all : ∀ q, q ∈ qs) : g.Table :=
  g.build abc full [] (qs.flatMap fun p => [(.block,p),(.outer,p),(.out,p)])
    (by simp) (by
      rintro ⟨k,q⟩ _
      apply List.mem_flatMap.mpr
      refine ⟨q,all q,?_⟩
      cases k <;> simp)

def nonzero (t : g.Table) : Bool :=
  t.data.any (fun | (.out,q) => g.accept q | _ => false)

omit [DecidableEq Q] in
theorem nonzero_correct (t : g.Table) :
    g.nonzero t = true ↔ ∃ w, g.accept (g.eval w) = true := by
  rw [nonzero,List.any_eq_true]
  constructor
  · rintro ⟨⟨k,q⟩,hq,e⟩
    cases k with
    | block | outer => contradiction
    | out =>
      obtain ⟨w,ew⟩ := t.real _ hq
      exact ⟨w,by rw [ew];exact e⟩
  · rintro ⟨w,hw⟩
    exact ⟨(.out,_),g.closedOut t.closed w,hw⟩

end Algebra
end Nested
#print axioms Nested.Algebra.nonzero_correct
