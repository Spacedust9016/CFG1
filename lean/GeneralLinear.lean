import Feedback
namespace Spine
namespace LinearCFG
open Unmarked
variable {A : Type} {n : Nat}

/-- Base rules i → u, recursive i → a j v, and right-only i → j v with v nonempty. -/
structure Rules (A : Type) (n : Nat) extends Grammar A A n where
  right : Fin n → Row A n
  proper : ∀ i, ∀ t ∈ right i, t.2 ≠ []

def gen (G : Rules A n) (abc : List A) : Nat → Fin n → List (List A)
  | 0 => fun _ => []
  | f+1 => fun i => G.base i ++ expand (G.right i) (gen G abc f) ++
      abc.flatMap fun a => (expand (G.step i a) (gen G abc f)).map (a :: ·)

def Language (G : Rules A n) (abc : List A) (i : Fin n) (w : List A) :=
  ∃ f, w ∈ gen G abc f i

def Unambiguous (G : Rules A n) (abc : List A) (i : Fin n) :=
  ∀ f, (gen G abc f i).Nodup

theorem monotone (G : Rules A n) (abc : List A) (f g : Nat) (fg : f ≤ g)
    (i : Fin n) (w : List A) (hw : w ∈ gen G abc f i) :
    w ∈ gen G abc g i := by
  induction f generalizing g i w with
  | zero => simp [gen] at hw
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [gen,List.mem_append,List.mem_flatMap,List.mem_map,expand] at hw ⊢
      rcases hw with (hb | ⟨t,ht,v,hv,eq⟩) | ⟨a,ha,u,⟨t,ht,v,hv,eq⟩,eu⟩
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr ⟨t,ht,v,ih g (by omega) _ v hv,eq⟩)
      · exact Or.inr ⟨a,ha,u,⟨t,ht,v,ih g (by omega) _ v hv,eq⟩,eu⟩

variable [DecidableEq A] (G : Rules A n)

theorem strict : Strict (mat G.right) := by
  intro x;funext i
  have aux (l : Row A n) (h : ∀ t ∈ l, t.2 ≠ []) : row l x [] = false := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨j,c⟩ := t
      have e : c ≠ [] := h (j,c) (by simp)
      simp [row,push,e,ih (fun t ht => h t (by simp [ht]))]
  exact aux _ (G.proper i)

def init := encode G.base []

def rhs (a : A) : Aff A (Fin n) (Fin n) :=
  ⟨trans G.toGrammar a,matLin _,
    add (sub (encode G.base) a) (sub (mat G.right (root (init G))) a)⟩

def sys : Sys A (Fin n) :=
  ⟨init G, fun a => (Aff.linear (undo (mat G.right))
    (undo_lin _ (matLin _) (strict G))).after (rhs G a)⟩

def val := (sys G).value

theorem unfolded (a : A) (w : List A) (i : Fin n) :
    val G (a::w) i = (encode G.base (a::w) i ^^ mat G.right (val G) (a::w) i ^^
                        trans G.toGrammar a (val G) w i) := by
  have h : sub (val G) a = undo (mat G.right) ((rhs G a).eval (val G)) := by
    rw [show sub (val G) a = ((sys G).step a).eval (val G) from (sys G).solution.2 _]
    simp only [sys,Aff.after_eval,Aff.eval_linear]
  have eq := undo_eq _ (matLin G.right) (strict G) ((rhs G a).eval (val G))
  rw [← h] at eq
  have hi := congrFun (congrFun eq w) i
  have h0 : val G [] = init G := (sys G).solution.1
  rw [(matLin G.right).recEq (val G),h0]
  simp only [rhs,Aff.eval,add] at hi
  change (val G (a::w) i ^^ mat G.right (sub (val G) a) w i) =
    (trans G.toGrammar a (val G) w i ^^ (encode G.base (a::w) i ^^
     mat G.right (root (init G)) (a::w) i)) at hi
  conv => rhs; rw [Bool.xor_left_comm,← Bool.xor_assoc]
  have aux (x y b c t : Bool) (e : (x ^^ y) = (t ^^ (b ^^ c))) :
      x = (c ^^ b ^^ y ^^ t) := by
    cases x <;> cases y <;> cases b <;> cases c <;> cases t <;> simp_all
  exact aux _ _ _ _ _ hi

theorem finiteGen (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc) (f : Nat) :
    Agree (encode (gen G abc f)) (val G) f := by
  induction f with
  | zero => intro w hw;omega
  | succ f ih =>
    intro w hw
    have er := strict_causal (matLin G.right) (strict G) ih w hw
    funext i
    cases w with
    | nil =>
      have h0 : val G [] = encode G.base [] := (sys G).solution.1
      rw [h0]
      change par (gen G abc (f+1) i) [] = par (G.base i) []
      rw [gen,par_app,par_heads_nil,par_app,par_expand]
      have ez := congrFun (strict G (encode (gen G abc f))) i
      change row (G.right i) (encode (gen G abc f)) [] = false at ez
      rw [ez];simp
    | cons a w =>
      have et := (matLin (fun j => G.step j a)).causal ih w (by simpa using hw)
      rw [unfolded]
      change par (gen G abc (f+1) i) _ = _
      rw [gen,par_app,par_heads _ _ nd,if_pos (full a),par_app,par_expand,par_expand]
      change (encode G.base (a::w) i ^^ mat G.right (encode (gen G abc f)) (a::w) i ^^
        mat (fun j => G.step j a) (encode (gen G abc f)) w i) = _
      rw [er,et];rfl

theorem language_val (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (i : Fin n) (hi : Unambiguous G abc i) (w : List A) :
    Language G abc i w ↔ val G w i = true := by
  constructor
  · rintro ⟨f,hf⟩
    rw [← finiteGen G abc nd full (w.length+1+f) w (by omega)]
    exact (par_nodup _ (hi _) w).mpr (monotone _ _ f _ (by omega) i w hf)
  · rw [← finiteGen G abc nd full (w.length+1) w (by omega)]
    exact fun e => ⟨_,(par_nodup _ (hi _) w).mp e⟩


omit [DecidableEq A] in
def widthR (abc : List A) := width G.toGrammar abc +
  maxLen ((states n).flatMap (fun i => (G.right i).map Prod.snd))

omit [DecidableEq A] in
def countR (abc : List A) :=
  2 ^ ((shortWords abc (widthR G abc+1)).length * (states n).length)

theorem right_short (abc : List A) (v : Bits (Fin n)) :
    Short (mat G.right (root v)) (widthR G abc) := by
  intro w hw;funext i
  apply row_short;intro t ht e
  have h : t.2.length ≤ maxLen ((states n).flatMap (fun j => (G.right j).map Prod.snd)) :=
    len_mem _ _ (List.mem_flatMap.mpr ⟨i,total _,List.mem_map.mpr ⟨t,ht,rfl⟩⟩)
  rw [e] at h;unfold widthR at hw;omega

theorem bounded (abc : List A) (full : ∀ a, a ∈ abc) (a : A) :
    Size ((sys G).step a) (countR G abc * countR G abc) := by
  have le : width G.toGrammar abc ≤ widthR G abc := Nat.le_add_right _ _
  have hr : Size (Aff.linear (mat G.right) (matLin _)) (countR G abc) :=
    finiteSize _ abc full _ total (by intro w _;rfl) (right_short G abc)
  apply (undoSize _ _ (strict G) hr).after
  apply finiteSize _ abc full _ total
  · intro w hw;funext i
    have hn : a::w ∉ G.base i := by
      intro h
      have he : (a::w).length ≤ width G.toGrammar abc :=
        len_mem _ _ (List.mem_flatMap.mpr ⟨i,total _,List.mem_append.mpr (Or.inl h)⟩)
      simp at he;omega
    change (par (G.base i) (a::w) ^^ mat G.right (root (init G)) (a::w) i) = false
    rw [par_absent _ _ hn,right_short G abc _ _ (by simp;omega)];rfl
  · intro v w hw;funext i
    apply row_short;intro t ht e
    have he : t.2.length ≤ width G.toGrammar abc :=
      len_mem _ _ (List.mem_flatMap.mpr ⟨i,total _,List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨a,full _,List.mem_map.mpr ⟨t,ht,rfl⟩⟩))⟩)
    rw [e] at he;omega

/-- Exhaustive procedure, included for computability rather than speed. -/
def checkLinear (abc : List A) (i j : Fin n) : Bool :=
  (shortWords abc (limit n (countR G abc * countR G abc))).all fun w =>
    val G w i == val G w j

theorem checkLinear_correct (abc : List A) (nd : abc.Nodup) (full : ∀ a, a ∈ abc)
    (i j : Fin n) (hi : Unambiguous G abc i) (hj : Unambiguous G abc j) :
    checkLinear G abc i j = true ↔ (∀ w, Language G abc i w ↔ Language G abc j w) := by
  have obs (w : List A) : (diff A i j).rowFn (val G) w = z ↔
      (Language G abc i w ↔ Language G abc j w) := by
    rw [language_val G abc nd full i hi,language_val G abc nd full j hj]
    exact ⟨fun e => (xorOff _ _).mp (congrFun e ()),fun e => funext fun _ => (xorOff _ _).mpr e⟩
  simp only [checkLinear,List.all_eq_true,shortWords_spec abc full,beq_iff_eq]
  constructor
  · intro yes
    have ht : Size (asAff (diff A i j)) (countR G abc * countR G abc) := by
      refine ⟨[zero],?_,by simp,by simp [asAff,diff],?_⟩
      · have pos : 0 < countR G abc := Nat.pow_pos (by decide)
        exact Nat.mul_pos pos pos
      · intro r hr x a
        simp only [List.mem_singleton] at hr
        subst r;exact ⟨zero,by simp,rfl⟩
    have small : Pass (diff A i j) (sys G).value (limit n (countR G abc * countR G abc)) := by
      intro w hw; funext k
      change (val G w i ^^ val G w j) = false
      rw [yes w hw,Bool.xor_self]
    have result := linear_bound (sys G) (fun _ : Unit => diff A i j)
      (bounded G abc full) (fun _ => ht) (fun _ => small) ()
    exact fun w => (obs w).mp (congrFun result w)
  · intro e w _
    have eq := congrFun ((obs w).mpr (e w)) ()
    change (val G w i ^^ val G w j) = false at eq
    cases h1 : val G w i <;> cases h2 : val G w j <;> simp_all

end LinearCFG
end Spine
#print axioms Spine.LinearCFG.checkLinear_correct
