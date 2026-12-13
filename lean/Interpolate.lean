import Separate

/-! Eliminate the need for a supplied block interpretation. Choose
test words and build a dual family by finite Gaussian elimination on
the singleton series. Distinct symbols may have identical series or
arbitrary linear relations. -/
namespace Branch.Block
open Adic
variable {N A : Type} {G : Grammar N A}

def Atoms (p : Poly N) := ∀ s ∈ p, ∃ x, s = [x]

def Visible (G : Grammar N A) (w : List A) := ∀ x, Clear (lit G [x]) w

/-- The only requirement is that a live XOR of singletons can be
observed without earlier prefix hits. It need not be true of all
the supporting words of the XOR. -/
def Detect (G : Grammar N A) :=
  ∀ p, Atoms p → ¬Vanish G p → ∃ w, Visible G w ∧ sem G p w = true

def blend (B : List A → Poly N) (ws : List (List A)) (f : Series A) : Poly N :=
  ws.flatMap (fun w => if f w then B w else [])

theorem blend_eval (G : Grammar N A) (B : List A → Poly N) (ws : List (List A))
    (f : Series A) (u : List A) :
    sem G (blend B ws f) u = sum ws (fun w => f w && sem G (B w) u) := by
  unfold sem blend;rw [sum_bind];apply sum_congr;intro w _
  cases f w <;> simp [sum]

theorem blend_atoms (B : List A → Poly N) (ws : List (List A))
    (f : Series A) (h : ∀ w, Atoms (B w)) : Atoms (blend B ws f) := by
  intro s hs
  obtain ⟨w,_,e⟩ := List.mem_flatMap.mp hs
  split at e
  · exact h w s e
  · contradiction

variable [DecidableEq A]

structure Frame (G : Grammar N A) (ns : List N)
    (B : List A → Poly N) (ws : List (List A)) : Prop where
  nodup : ws.Nodup
  visible : ∀ w ∈ ws, Visible G w
  atoms : ∀ w, Atoms (B w)
  dual : ∀ w ∈ ws, ∀ v ∈ ws, sem G (B w) v = decide (w = v)
  spans : ∀ x ∈ ns, ∀ u, sem G (blend B ws (lit G [x])) u = lit G [x] u

theorem select (xs : List (List A)) (nd : xs.Nodup)
    (x : List A) (hx : x ∈ xs) (f : List A → Bool) :
    sum xs (fun y => f y && decide (y = x)) = f x := by
  have eq : sum xs (fun y => f y && decide (y = x)) =
      sum xs (fun y => decide (x = y) && f x) := by
    apply sum_congr
    intro y _;by_cases e : x = y
    · subst y;simp
    · simp [e,Ne.symm e]
  rw [eq,sum_and]
  simp [unique_bit x xs nd hx]

def pivot (G : Grammar N A) (B : List A → Poly N) (v : List A) (r : Poly N)
    (w : List A) : Poly N :=
  if w = v then r else B w ++ (if sem G (B w) v then r else [])

theorem pivot_eval (G : Grammar N A) (B : List A → Poly N) (v : List A) (r : Poly N)
    (w u : List A) (ne : w ≠ v) :
    sem G (pivot G B v r w) u =
      (sem G (B w) u ^^ (sem G (B w) v && sem G r u)) := by
  simp only [pivot,if_neg ne,sem_add,sx]
  cases sem G (B w) v <;> simp [sem,sum]

theorem pivot_blend (G : Grammar N A) (B : List A → Poly N)
    (ws : List (List A)) (v : List A) (fresh : v ∉ ws) (r : Poly N)
    (f : Series A) (u : List A) :
    sem G (blend (pivot G B v r) (v::ws) f) u =
    (sem G (blend B ws f) u ^^
      ((f v ^^ sem G (blend B ws f) v) && sem G r u)) := by
  rw [blend_eval,sum,show pivot G B v r v = r by simp [pivot]]
  have eq : sum ws (fun w => f w && sem G (pivot G B v r w) u) =
      sum ws (fun w => (f w && sem G (B w) u) ^^
        ((f w && sem G (B w) v) && sem G r u)) := by
    apply sum_congr;intro w hw
    rw [pivot_eval _ _ _ _ _ _ (by intro e;subst w;contradiction)]
    cases f w <;> simp
  rw [eq,sum_xor,sum_and,← blend_eval,← blend_eval]
  exact (show ∀ a b c d : Bool, ((a && d) ^^ (b ^^ (c && d))) =
    (b ^^ ((a ^^ c) && d)) by decide) _ _ _ _

theorem frame (h : Detect G) (ns : List N) :
    ∃ B ws, Frame G ns B ws := by
  classical
  induction ns with
  | nil => exact ⟨fun _ => [],[],by constructor <;> simp [Atoms]⟩
  | cons x ns ih =>
    obtain ⟨B,ws,k⟩ := ih
    let r := [x] :: blend B ws (lit G [x])
    have obs (u) : sem G r u = (lit G [x] u ^^ sem G (blend B ws (lit G [x])) u) := rfl
    by_cases z : Vanish G r
    · refine ⟨B,ws,k.nodup,k.visible,k.atoms,k.dual,?_⟩
      intro y hy u
      rcases List.mem_cons.mp hy with rfl|m
      · have e := z u;rw [obs] at e
        exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ e
      · exact k.spans _ m _
    have atoms : Atoms r := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl|m
      · exact ⟨_,rfl⟩
      · exact blend_atoms _ _ _ k.atoms _ m
    obtain ⟨v,hv,hit⟩ := h r atoms z
    have gone (w) (hw : w ∈ ws) : sem G r w = false := by
      rw [obs,blend_eval]
      have a := select ws k.nodup w hw (lit G [x])
      rw [sum_congr _ _ _ (fun y hy => congrArg (fun b => lit G [x] y && b) (k.dual y hy w hw)),
        a,Bool.xor_self]
    have fresh : v ∉ ws := by intro m;rw [gone _ m] at hit;contradiction
    have ne (w) (hw : w ∈ ws) : w ≠ v := by intro e;subst w;contradiction
    refine ⟨pivot G B v r,v::ws,List.nodup_cons.mpr ⟨fresh,k.nodup⟩,?_,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|m
      · exact hv
      · exact k.visible _ m
    · intro w s hs
      unfold pivot at hs
      split at hs
      · exact atoms s hs
      · rcases List.mem_append.mp hs with m|m
        · exact k.atoms w s m
        · split at m
          · exact atoms s m
          · contradiction
    · intro w hw t ht
      rcases List.mem_cons.mp hw with e|m
      · subst w;rw [show pivot G B v r v = r by simp [pivot]]
        rcases List.mem_cons.mp ht with e|n
        · subst t;simp [hit]
        · simp [gone _ n,Ne.symm (ne t n)]
      · rw [pivot_eval _ _ _ _ _ _ (ne w m)]
        rcases List.mem_cons.mp ht with e|n
        · subst t;simp [hit,ne w m]
        · simp [gone _ n,k.dual w m t n]
    · intro y hy u
      rw [pivot_blend G B ws v fresh]
      rcases List.mem_cons.mp hy with e|m
      · subst y;rw [← obs v,hit,obs u];simp [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
      · simp [k.spans _ m]

def read (G : Grammar N A) : Grammar N (List A) :=
  fun x w => if lit G [x] w then [[]] else []

omit [DecidableEq A] in
theorem read_linear (G : Grammar N A) (ws : List (List A)) : Linear (read G) ws := by
  intro w _ x t ht
  unfold read at ht;split at ht
  · obtain rfl := List.mem_singleton.mp ht;simp
  · contradiction

theorem read_model (ns : List N) (full : ∀ x, x ∈ ns) {B ws}
    (k : Frame G ns B ws) : Models G (read G) B ws := by
  intro x u
  rw [law,sem_cons,sx,← k.spans x (full x) u]
  have e : image (read G) B ws [[x]] = blend B ws (lit G [x]) := by
    unfold image blend
    congr 1
    funext w
    cases h : lit G [x] w <;> simp [deriv,step,read,h,times]
  rw [e,Bool.xor_self]

theorem frame_sep {ns : List N} {B ws} (k : Frame G ns B ws) :
    Separates (fun i => sem G (B i)) ws := by
  intro c hc
  obtain ⟨w,hw,hit⟩ := hc
  refine ⟨w,?_,?_⟩
  · intro v _ u t ne e
    change sum (B v) (fun s => run G s u) = false
    rw [sum_congr _ _ (fun _ => false) (by
      intro s hs
      obtain ⟨x,rfl⟩ := k.atoms v s hs
      exact k.visible w hw x u t ne e)]
    exact sum_zero _ _ (fun _ => rfl)
  · rw [sum_congr _ _ (fun v => c v && decide (v = w)) (by
      intro v hv;dsimp;rw [k.dual v hv w hw,Bool.and_comm]),select ws k.nodup w hw c,hit]

theorem detect_compression (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (h : Detect G) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] := by
  obtain ⟨B,ws,k⟩ := frame h ns
  apply compress abc nd all ns full (read_model ns full k) _ (frame_sep k) (read_linear G ws)
  intro w s hs
  obtain ⟨x,rfl⟩ := k.atoms w s hs
  simp

end Branch.Block
#print axioms Branch.Block.detect_compression
