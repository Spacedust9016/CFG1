import Grammar
import Bound

/-! No delimiter. Every recursive rule emits one initial letter and
    an arbitrary fixed suffix. Multiple choices may share their letter. -/
namespace Spine
namespace Unmarked
variable {A I J : Type} {n k : Nat}

def choices (l : List I) : List (List I) :=
  match l with
  | [] => [[]]
  | i::t => choices t ++ (choices t).map (i :: ·)

theorem choices_length (l : List I) : (choices l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [choices,ih,Nat.pow_succ,Nat.mul_two]

theorem choices_filter (l : List I) (p : I → Bool) : l.filter p ∈ choices l := by
  induction l with
  | nil => simp [choices]
  | cons i l ih =>
    cases e : p i
    · simp [choices,List.filter_cons,e,ih]
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨_,ih,by simp [List.filter_cons,e]⟩))

def Short (x : S A I) (k : Nat) := ∀ w : List A, k < w.length → x w = z

theorem finiteSize (t : Aff A I J) (abc : List A) (full : ∀ a, a ∈ abc)
    (states : List J) (total : ∀ i, i ∈ states)
    (bias : Short t.bias k) (imp : ∀ v, Short (t.op (root v)) k) :
    Size t (2 ^ ((shortWords abc (k+1)).length * states.length)) := by
  classical
  let pts := (shortWords abc (k+1)).flatMap (fun w => states.map (fun j => (w,j)))
  let val := fun l : List (List A × J) => fun w j => decide ((w,j) ∈ l)
  let M := (choices pts).map val
  have mem (x : S A J) (hx : Short x k) : x ∈ M := by
    refine List.mem_map.mpr ⟨_,choices_filter pts (fun r => x r.1 r.2),?_⟩
    funext w j
    by_cases h : k < w.length
    · simp [val,List.mem_filter,hx w h,z]
    · have hm : (w,j) ∈ pts := List.mem_flatMap.mpr
        ⟨w,(shortWords_spec abc full w).mpr (by omega),List.mem_map.mpr ⟨j,total j,rfl⟩⟩
      simp [val,List.mem_filter,hm]
  refine ⟨M,?_,mem zero (by intro w _;rfl),mem _ bias,?_⟩
  · simp only [M,List.length_map,choices_length,pts,pairLength,Nat.le_refl]
  intro r hr x a
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  -- Every sublist contains only points of pts.
  have subset {X : Type} (u v : List X) (hv : v ∈ choices u) : ∀ i ∈ v, i ∈ u := by
    induction u generalizing v with
    | nil => simp [choices] at hv; simp [hv]
    | cons i u ih =>
      rcases List.mem_append.mp hv with h|h
      · exact fun j hj => List.mem_cons_of_mem i (ih v h j hj)
      · obtain ⟨v,hmem,rfl⟩ := List.mem_map.mp h
        intro j hj
        rcases List.mem_cons.mp hj with rfl|e
        · simp
        · exact List.mem_cons_of_mem _ (ih v hmem j e)
  let u := add (sub (t.op (root (x []))) a) (sub (val l) a)
  refine ⟨u,mem u ?_,?_⟩
  · intro w hw
    funext j
    have hn : (a::w,j) ∉ l := by
      intro hh
      obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp (subset pts l hl _ hh)
      obtain ⟨i,_,ee⟩ := List.mem_map.mp he
      have hv' := (shortWords_spec abc full v).mp hv
      have e : v = a::w := congrArg Prod.fst ee
      simp [e] at hv';omega
    simp [u,sub,add,imp _ (a::w) (by simp;omega),val,hn,z]
  · funext w j
    simp only [sub,add,u,t.lin.recEq x a w j]
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

variable [DecidableEq A]

/-- All derivations using at most fuel production steps.
    Each entry is the entire terminal string of one derivation. -/
def generate (G : Grammar A A n) (abc : List A) : Nat → Fin n → List (List A)
  | 0 => fun _ => []
  | fuel+1 => fun i => G.base i ++ abc.flatMap fun a =>
      (expand (G.step i a) (generate G abc fuel)).map (a :: ·)

def Lang (G : Grammar A A n) (abc : List A) (i : Fin n) (w : List A) :=
  ∃ fuel, w ∈ generate G abc fuel i

def Unique (G : Grammar A A n) (abc : List A) (i : Fin n) :=
  ∀ fuel, (generate G abc fuel i).Nodup

def system (G : Grammar A A n) : Sys A (Fin n) :=
  ⟨encode G.base [],fun a => ⟨trans G a,matLin _,sub (encode G.base) a⟩⟩

theorem par_cons_map (l : List (List A)) (a b : A) (w : List A) :
    par (l.map (a :: ·)) (b :: w) = if a = b then par l w else false := by
  induction l with
  | nil => simp [par]
  | cons u l ih => by_cases h : a = b <;> simp only [List.map_cons,par,ih] <;> simp [h]

theorem par_nil_map (l : List (List A)) (a : A) :
    par (l.map (a :: ·)) [] = false := by
  induction l <;> simp_all [par]

theorem par_heads (l : A → List (List A)) (abc : List A) (h : abc.Nodup)
    (a : A) (w : List A) :
    par (abc.flatMap (fun b => (l b).map (b :: ·))) (a::w) =
      if a ∈ abc then par (l a) w else false := by
  induction abc with
  | nil => simp [par]
  | cons b abc ih =>
    obtain ⟨ne,ht⟩ := List.nodup_cons.mp h
    by_cases e : b = a
    · subst b; simp [par_app,par_cons_map,ih ht,ne]
    · simp [par_app,par_cons_map,ih ht,e,Ne.symm e]

theorem par_heads_nil (l : A → List (List A)) (abc : List A) :
    par (abc.flatMap (fun b => (l b).map (b :: ·))) [] = false := by
  induction abc <;> simp_all [par_app,par_nil_map,par]

theorem iter_gen (G : Grammar A A n) (abc : List A) (h : abc.Nodup) (full : ∀ a, a ∈ abc)
    (fuel : Nat) : (system G).iter fuel = encode (generate G abc fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext w i
    cases w with
    | nil =>
      change par (G.base i) [] = par (generate G abc (fuel+1) i) []
      rw [generate,par_app,par_heads_nil,Bool.xor_false]
    | cons a w =>
      rw [Sys.iter,ih]
      change (row (G.step i a) (encode (generate G abc fuel)) w ^^ par (G.base i) (a::w)) =
        par (generate G abc (fuel+1) i) (a::w)
      rw [generate,par_app,par_heads,if_pos (full a),par_expand,Bool.xor_comm]
      exact h

theorem grow (G : Grammar A A n) (abc : List A) (f g : Nat) (fg : f ≤ g)
    (i : Fin n) (w : List A) (hw : w ∈ generate G abc f i) :
    w ∈ generate G abc g i := by
  induction f generalizing g i w with
  | zero => simp [generate] at hw
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [generate,List.mem_append,List.mem_flatMap,List.mem_map,expand] at hw ⊢
      rcases hw with hb | ⟨a,ha,u,⟨t,ht,v,hv,eq⟩,eu⟩
      · exact Or.inl hb
      · exact Or.inr ⟨a,ha,u,⟨t,ht,v,ih g (by omega) _ v hv,eq⟩,eu⟩

theorem lang_value (G : Grammar A A n) (abc : List A) (h : abc.Nodup)
    (full : ∀ a, a ∈ abc) (i : Fin n) (hi : Unique G abc i) (w : List A) :
    Lang G abc i w ↔ (system G).value w i = true := by
  constructor
  · rintro ⟨f,hf⟩
    have eq := (system G).stable (w.length+1) (w.length+1+f) (by omega) w (by omega)
    unfold Sys.value
    rw [eq,iter_gen G abc h full]
    exact (par_nodup _ (hi _) w).mpr (grow _ _ f _ (by omega) i w hf)
  · unfold Sys.value
    rw [iter_gen G abc h full]
    exact fun e => ⟨_,(par_nodup _ (hi _) w).mp e⟩

def maxLen (l : List (List A)) := l.foldr (fun w m => max w.length m) 0

omit [DecidableEq A] in
theorem len_mem (l : List (List A)) (v : List A) (hv : v ∈ l) : v.length ≤ maxLen l := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    change v.length ≤ max w.length (maxLen l)
    rcases List.mem_cons.mp hv with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def states (n : Nat) := List.ofFn (fun i : Fin n => i)
theorem total (i : Fin n) : i ∈ states n := List.mem_ofFn.mpr ⟨_,rfl⟩

def width (G : Grammar A A n) (abc : List A) :=
  maxLen ((states n).flatMap (fun i =>
    G.base i ++ abc.flatMap (fun a => (G.step i a).map Prod.snd)))

theorem par_absent (l : List (List A)) (w : List A) (hw : w ∉ l) : par l w = false := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp at hw
    simp [par,Ne.symm hw.1,ih hw.2]

theorem push_imp (c : List A) (v : Bits (Fin n)) (i : Fin n) (w : List A) (e : c ≠ w) :
    push c (fun u => root v u i) w = false := by
  cases w <;> simp [push,root,z,e]

theorem row_short (r : Row A n) (v : Bits (Fin n)) (w : List A)
    (h : ∀ t ∈ r, t.2 ≠ w) : row r (root v) w = false := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨i,c⟩ := t
    rw [row,push_imp _ _ _ _ (h (i,c) (by simp)),ih (fun u hu => h u (by simp [hu]))]
    rfl

def modes (G : Grammar A A n) (abc : List A) :=
  2 ^ ((shortWords abc (width G abc + 1)).length * (states n).length)

theorem step_size (G : Grammar A A n) (abc : List A) (full : ∀ a, a ∈ abc)
    (a : A) : Size ((system G).step a) (modes G abc) := by
  apply finiteSize _ abc full _ total
  · intro w hw; funext i
    apply par_absent
    intro h
    have he : (a::w).length ≤ width G abc :=
      len_mem _ _ (List.mem_flatMap.mpr ⟨i,total _,List.mem_append.mpr (Or.inl h)⟩)
    simp at he;omega
  · intro v w hw; funext i
    apply row_short
    intro t ht e
    have he : t.2.length ≤ width G abc :=
      len_mem _ _ (List.mem_flatMap.mpr ⟨i,total _,List.mem_append.mpr (Or.inr
        (List.mem_flatMap.mpr ⟨a,full _,List.mem_map.mpr ⟨t,ht,rfl⟩⟩))⟩)
    rw [e] at he;omega

def diff (A : Type) (i j : Fin n) : Test A (Fin n) where
  rowFn x w _ := x w i ^^ x w j
  lin := {
    plus := by intro x y; funext w k; simp [add,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    empty := by intro x e; funext k; simp [e,z]
    branch := by intros; rfl }
  target := zero

omit [DecidableEq A] in
theorem diff_size (G : Grammar A A n) (abc : List A) (i j : Fin n) :
    Size (asAff (diff A i j)) (modes G abc) := by
  refine ⟨[zero],?_,by simp,by simp [asAff,diff],?_⟩
  · change 1 ≤ 2 ^ _
    exact Nat.pow_pos (by decide)
  · intro r hr x a
    simp only [List.mem_singleton] at hr
    subst r; exact ⟨zero,by simp,rfl⟩

/-- No split symbol is required. -/
theorem language_bound (G : Grammar A A n) (abc : List A) (h : abc.Nodup)
    (full : ∀ a, a ∈ abc) (i j : Fin n) (hi : Unique G abc i) (hj : Unique G abc j) :
    (∀ w, Lang G abc i w ↔ Lang G abc j w) ↔
    (∀ w : List A, w.length < limit n (modes G abc) → (Lang G abc i w ↔ Lang G abc j w)) := by
  constructor
  · exact fun e w _ => e w
  intro short
  have obs (w : List A) : (diff A i j).rowFn (system G).value w = z ↔
      (Lang G abc i w ↔ Lang G abc j w) := by
    rw [lang_value G abc h full i hi,lang_value G abc h full j hj]
    exact ⟨fun e => (xorOff _ _).mp (congrFun e ()),fun e => funext fun _ => (xorOff _ _).mpr e⟩
  have small : Pass (diff A i j) (system G).value (limit n (modes G abc)) :=
    fun w hw => (obs w).mpr (short w hw)
  have result := linear_bound (system G) (fun _ : Unit => diff A i j)
    (step_size G abc full) (fun _ => diff_size G abc i j) (fun _ => small) ()
  exact fun w => (obs w).mp (congrFun result w)

def decideEqLang (G : Grammar A A n) (abc : List A) (i j : Fin n) : Bool :=
  (shortWords abc (limit n (modes G abc))).all fun w =>
    (system G).value w i == (system G).value w j

theorem decide_correct (G : Grammar A A n) (abc : List A) (h : abc.Nodup)
    (full : ∀ a, a ∈ abc) (i j : Fin n) (hi : Unique G abc i) (hj : Unique G abc j) :
    decideEqLang G abc i j = true ↔ (∀ w, Lang G abc i w ↔ Lang G abc j w) := by
  rw [language_bound G abc h full i j hi hj]
  simp only [decideEqLang,List.all_eq_true,shortWords_spec abc full,beq_iff_eq,
    lang_value G abc h full i hi,lang_value G abc h full j hj]
  apply forall_congr';intro w;apply forall_congr';intro _
  cases (system G).value w i <;> cases (system G).value w j <;> decide

end Unmarked
end Spine
#print axioms Spine.Unmarked.decide_correct
