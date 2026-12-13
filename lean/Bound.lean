import Linear
namespace Spine
variable {A I J K : Type} {n m l : Nat}

theorem addz (x : S A I) : add x zero = x := by funext w i; simp [add,zero,z]
theorem zadd (x : S A I) : add zero x = x := by funext w i; simp [add,zero,z]
theorem azero (x y : S A I) : add x y = zero ↔ x = y := by
  simp only [funext_iff,add,zero,z]
  apply forall_congr'; intro w; apply forall_congr'; intro i
  cases x w i <;> cases y w i <;> decide

/-- A finite set of possible residual biases. The linear part acts on
    the unprocessed part of the input at each node. -/
def Closed (f : S A I → S A J) (M : List (S A J)) :=
  ∀ r ∈ M, ∀ (x : S A I) (a : A), ∃ u ∈ M,
    sub (add (f x) r) a = add (f (sub x a)) u

def Size (t : Aff A I J) (m : Nat) := ∃ M : List (S A J),
  M.length ≤ m ∧ zero ∈ M ∧ t.bias ∈ M ∧ Closed t.op M

def asAff (t : Test A I) : Aff A I Unit := ⟨t.rowFn,t.lin,t.target⟩

theorem Size.mono {t : Aff A I J} (h : Size t m) (e : m ≤ l) : Size t l := by
  obtain ⟨M,hm,rest⟩ := h
  exact ⟨M,Nat.le_trans hm e,rest⟩

theorem pairLength {X Y Z : Type} (s : List X) (t : List Y) (f : X → Y → Z) :
    (s.flatMap (fun x => t.map (f x))).length = s.length * t.length := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem Size.after {t : Aff A J K} {s : Aff A I J} (ht : Size t m) (hs : Size s l) :
    Size (t.after s) (m*l) := by
  obtain ⟨M,hm,zm,bm,cm⟩ := ht
  obtain ⟨N,hn,zn,bn,cn⟩ := hs
  let f := fun r u => add (t.op u) r
  refine ⟨M.flatMap (fun r => N.map (f r)),?_,?_,?_,?_⟩
  · rw [pairLength]; exact Nat.mul_le_mul hm hn
  · exact List.mem_flatMap.mpr ⟨_,zm,List.mem_map.mpr ⟨_,zn,by simp [f,t.lin.zmap,addz]⟩⟩
  · exact List.mem_flatMap.mpr ⟨_,bm,List.mem_map.mpr ⟨_,bn,rfl⟩⟩
  · intro r hr x a
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨u',hu',eu⟩ := cn _ hu x a
    obtain ⟨v',hv',ev⟩ := cm _ hv (add (s.op x) u) a
    refine ⟨f v' u',List.mem_flatMap.mpr ⟨_,hv',List.mem_map.mpr ⟨_,hu',rfl⟩⟩,?_⟩
    rw [eu,t.lin.plus,t.lin.plus] at ev
    have assoc (x y z : S A K) : add (add x y) z = add x (add y z) := by
      funext w i; simp [add,Bool.xor_assoc]
    rw [assoc,assoc] at ev
    exact ev

theorem pullSize {t : Test A J} {s : Aff A I J} (ht : Size (asAff t) m) (hs : Size s l) :
    Size (asAff (t.pull s)) (m*l) := by
  have he : asAff (t.pull s) = (asAff t).after s := by
    simp only [asAff,Test.pull,Aff.after,Aff.eval]
    have comm : add t.target (t.rowFn s.bias) = add (t.rowFn s.bias) t.target := by
      funext w i; simp [add,Bool.xor_comm]
    rw [comm]
  rw [he]; exact ht.after hs

theorem Closed.deriv {f : S A I → S A J} (hf : Lin f) {M : List (S A J)}
    (hc : Closed f M) (r : S A J) (hr : r ∈ M) (a : A) : sub r a ∈ M := by
  obtain ⟨u,hu,e⟩ := hc r hr zero a
  have ee : sub (zero : S A I) a = zero := rfl
  rw [ee,hf.zmap,zadd,zadd] at e
  rw [e]; exact hu

theorem guardSize (d : Sys A I) (q : Test A I) (a : A)
    (hq : Size (asAff q) m) (hs : Size (d.step a) l) :
    Size (asAff (guardTest d q a)) (m*l) := by
  let new : Test A I := { q with
    target := add (sub q.target a) (sub (q.rowFn (root d.initial)) a) }
  have hnew : Size (asAff new) m := by
    obtain ⟨M,hm,hz,ht,hc⟩ := hq
    obtain ⟨u,hu,e⟩ := hc _ ht (root d.initial) a
    have ee : sub (root d.initial) a = zero := rfl
    rw [ee,(asAff q).lin.zmap,zadd] at e
    have he : (asAff new).bias = u := by
      rw [← e]; funext w i
      simp [new,asAff,add,sub,Bool.xor_comm]
    exact ⟨M,hm,hz,he.symm ▸ hu,hc⟩
  exact pullSize hnew hs

theorem peelSize (t : Test A I) (a : A) (hz : ∀ x, t.rowFn x [] = z)
    (ht : Size (asAff t) m) : Size (asAff (t.peel a hz)) m := by
  obtain ⟨M,hm,zm,bm,cm⟩ := ht
  let f := fun r : S A Unit => fun w : List A => r (w ++ [a])
  refine ⟨M.map f,by simpa, List.mem_map.mpr ⟨_,zm,rfl⟩,List.mem_map.mpr ⟨_,bm,rfl⟩,?_⟩
  intro u hu x b
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  obtain ⟨s,hs,e⟩ := cm r hr x b
  exact ⟨f s,List.mem_map.mpr ⟨_,hs,rfl⟩,funext fun w => congrFun e (w ++ [a])⟩

theorem projSize (p : Fin (n+1)) : Size (proj A p) 1 := by
  refine ⟨[zero],by simp,by simp,by simp [proj,Aff.linear],?_⟩
  intro r hr x a
  simp only [List.mem_singleton] at hr
  subst r
  exact ⟨zero,by simp,rfl⟩


theorem sectionSize (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (hp : q.rowFn (root (bit p)) [] () = true) (hq : Size (asAff q) m) :
    Size (sectionMap q p hp) m := by
  obtain ⟨M,hm,zm,bm,cm⟩ := hq
  let f := fun r : S A Unit => solve q.rowFn () p zero (fun w => r w ())
  let g := (sectionMap q p hp).op
  have ep (y : S A (Fin n)) (r : S A Unit) :
      drop p (add (g y) (f r)) = y := by
    rw [(dropLin p).plus]
    simp only [g,f,sectionMap,liftK,solve_drop,addz]
  have eq (y : S A (Fin n)) (r : S A Unit) :
      q.rowFn (add (g y) (f r)) = r := by
    rw [q.lin.plus]; funext w i; cases i
    simp [g,f,sectionMap,liftK,add,solve_output _ _ _ q.lin hp]
  have ez : f zero = zero := by
    symm
    exact solve_unique q.rowFn () p q.lin hp zero zero _ rfl (by
      intro w; rw [q.lin.zmap])
  refine ⟨M.map f,by simpa,List.mem_map.mpr ⟨_,zm,ez⟩,List.mem_map.mpr ⟨_,bm,rfl⟩,?_⟩
  intro u hu y a
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  let x := add (g y) (f r)
  obtain ⟨s,hs,es⟩ := cm r hr x a
  change sub (add (q.rowFn x) r) a = add (q.rowFn (sub x a)) s at es
  have ex : q.rowFn x = r := eq y r
  rw [ex,(azero r r).mpr rfl] at es
  have es' := (azero _ _).mp (Eq.symm es)
  refine ⟨f s,List.mem_map.mpr ⟨_,hs,rfl⟩,?_⟩
  apply joint_inj q p hp
  · change sub (drop p x) a = drop p (add (g (sub y a)) (f s))
    unfold x; rw [ep,ep]
  · exact es'.trans (eq _ _).symm

/-- A finite closed family cannot hide a first nonzero coefficient
    beyond the number of its members. -/
theorem shortMode (M : List (S A Unit)) (closed : ∀ r ∈ M, ∀ a, sub r a ∈ M)
    (x : S A Unit) (hx : x ∈ M) (w : List A) (hw : x w () = true) :
    ∃ v : List A, v.length < M.length ∧ x v () = true := by
  classical
  -- Choose a shortest successful path and remove its first node at each step.
  have aux (u : List A) (r : S A Unit) (N : List (S A Unit))
      (h : r u () = true) (short : ∀ v : List A, v.length < u.length → r v () = false)
      (path : ∀ (v t : List A), u = v ++ t →
        (fun w => r (v ++ w)) ∈ N) : u.length < N.length := by
    induction u generalizing r N with
    | nil => exact List.length_pos_of_mem (path [] [] rfl)
    | cons a u ih =>
      have hr : r ∈ N := path [] _ rfl
      have hs : ∀ v : List A, v.length < u.length → sub r a v () = false :=
        fun v hv => short (a::v) (by simpa)
      have bound := ih (sub r a) (N.erase r) h hs (by
        intro v t hv
        have ne : (fun w => sub r a (v ++ w)) ≠ r := by
          intro he
          have e1 := congrFun (congrFun he t) ()
          change r (a :: (v ++ t)) () = r t () at e1
          rw [← hv,h,short t (by simp [hv]; omega)] at e1
          contradiction
        exact (List.mem_erase_of_ne ne).mpr (path (a::v) t (by simp [hv])))
      rw [List.length_erase_of_mem hr] at bound
      simp; omega
  have all (v : List A) : (fun w => x (v ++ w)) ∈ M := by
    clear hw
    induction v generalizing x with
    | nil => exact hx
    | cons a v ih =>
      -- The success witness is irrelevant to closure.
      exact ih (sub x a) (closed x hx a)
  suffices ∀ k, ∀ u : List A, u.length = k → x u () = true →
      ∃ v : List A, v.length < M.length ∧ x v () = true from this _ w rfl hw
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu e
    by_cases sm : ∀ v : List A, v.length < u.length → x v () = false
    · exact ⟨u,aux u x M e sm (fun v _ _ => all v),e⟩
    · simp only [Classical.not_forall,Classical.not_imp,Bool.not_eq_false] at sm
      obtain ⟨v,hv,h⟩ := sm
      exact ih v.length (by omega) v rfl h

def Pass (t : Test A I) (x : S A I) (m : Nat) := Agree (t.rowFn x) t.target m

theorem boundedPivot (t : Test A (Fin n)) (h : Size (asAff t) m)
    (nonz : ¬ ∀ x, t.rowFn x = zero) :
    ∃ (q : Test A (Fin n)) (p : Fin n), q.rowFn (root (bit p)) [] () = true ∧
      Size (asAff q) m ∧ (∀ x, t.Holds x → q.Holds x) ∧
      ∀ x k, Pass t x (k+m) → Pass q x k := by
  classical
  have small : ∃ (v : Bits (Fin n)) (w : List A),
      w.length ≤ m ∧ t.rowFn (root v) w () = true := by
    obtain ⟨M,hm,zm,_,cm⟩ := h
    simp only [funext_iff,zero,z,Classical.not_forall,Bool.not_eq_false] at nonz
    obtain ⟨x,w,_,hw⟩ := nonz
    induction w generalizing x with
    | nil => exact ⟨x [],[],Nat.zero_le _,by rw [← t.lin.head x]; exact hw⟩
    | cons a w ih =>
      rw [t.lin.recEq] at hw
      cases he : t.rowFn (root (x [])) (a::w) () with
      | false =>
        rw [he,Bool.false_xor] at hw
        exact ih _ hw
      | true =>
        obtain ⟨r,hr,e⟩ := cm _ zm (root (x [])) a
        have ee : sub (root (x [])) a = zero := rfl
        rw [addz,ee,(asAff t).lin.zmap,zadd] at e
        have hz : sub (t.rowFn (root (x []))) a ∈ M := e.symm ▸ hr
        obtain ⟨u,hu,ew⟩ := shortMode M (Closed.deriv (asAff t).lin cm) _ hz w he
        exact ⟨x [],a::u,by simp;omega,ew⟩
  obtain ⟨v,w,hw,hv⟩ := small
  generalize e : w.reverse = u
  have hu : u.reverse = w := by simp [← e]
  rw [← hu] at hv hw
  rw [List.length_reverse] at hw
  clear e hu nonz w
  suffices ∃ (q : Test A (Fin n)) (p : Fin n), q.rowFn (root (bit p)) [] () = true ∧
      Size (asAff q) m ∧ (∀ x, t.Holds x → q.Holds x) ∧
      ∀ x k, Pass t x (k+u.length) → Pass q x k by
    obtain ⟨q,p,hp,hq,hn,hb⟩ := this
    exact ⟨q,p,hp,hq,hn,fun x k e => hb x k (fun w h => e w (by omega))⟩
  induction u generalizing t with
  | nil =>
    obtain ⟨p,hp⟩ := getPivot t.lin v () hv
    exact ⟨t,p,hp,h,fun x e => e,fun x k e w hw => e w (by omega)⟩
  | cons a u ih =>
    by_cases hz : ∀ x, t.rowFn x [] = z
    · rw [List.reverse_cons] at hv
      have hh := peelSize t a hz h
      have hu : u.length ≤ m := by simp at hw; omega
      obtain ⟨q,p,hp,hq,hn,hb⟩ := ih (t.peel a hz) hh hu hv
      refine ⟨q,p,hp,hq,fun x e => hn x (t.peel_nec a hz x e),?_⟩
      intro x k pass
      apply hb x k
      intro w hw'
      exact pass (w ++ [a]) (by simp at *; omega)
    · simp only [funext_iff,z,Classical.not_forall,Bool.not_eq_false] at hz
      obtain ⟨y,j,hy⟩ := hz
      obtain ⟨p,hp⟩ := getPivot t.lin (y []) j (by rw [← t.lin.head y]; exact hy)
      exact ⟨t,p,hp,h,fun x e => e,fun x k e w hw => e w (by omega)⟩

theorem agreeSolve (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (y : S A (Fin n)) (b c : List A → Bool) (e : ∀ w : List A, w.length < m → b w = c w) :
    Agree (solve q.rowFn () p y b) (solve q.rowFn () p y c) m := by
  intro w
  induction w generalizing m y b c with
  | nil => intro h; rw [solve,solve,e [] h]
  | cons a w ih =>
    intro h
    rw [solve,solve,e [] (by simp;omega)]
    apply ih (m := m-1)
    · intro v hv; simp only [nextGoal,e (a::v) (by simp;omega)]
    · simp at h; omega

theorem near (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (hp : q.rowFn (root (bit p)) [] () = true)
    (x : S A (Fin (n+1))) (hq : Pass q x m) :
    Agree ((sectionMap q p hp).eval (drop p x)) x m := by
  let y := drop p x
  let a := (sectionMap q p hp).eval y
  have h1 : a = solve q.rowFn () p y (fun w => q.target w ()) :=
    solve_unique q.rowFn () p q.lin hp a _ _ (section_drop q p hp y)
      (fun w => congrFun (congrFun (section_holds q p hp y) w) ())
  have h2 : x = solve q.rowFn () p y (fun w => q.rowFn x w ()) :=
    solve_unique q.rowFn () p q.lin hp x _ _ rfl (fun _ => rfl)
  exact (show Agree a x m from by
    conv => arg 1; rw [h1]
    conv => arg 2; rw [h2]
    exact agreeSolve q p _ _ _ (fun w hw => congrFun (hq w hw).symm ()))

theorem approx (q : Test A (Fin (n+1))) (p : Fin (n+1))
    (hp : q.rowFn (root (bit p)) [] () = true)
    (d : Sys A (Fin (n+1))) (hq : Pass q d.value m) :
    let s := sectionMap q p hp
    let e := reduceSys d p s
    Agree (s.eval e.value) d.value m := by
  let s := sectionMap q p hp
  let e := reduceSys d p s
  have close : Agree (s.eval (drop p d.value)) d.value m := near q p hp _ hq
  have aux (k : Nat) (hk : k ≤ m) : Agree e.value (drop p d.value) k := by
    induction k with
    | zero => intro w hw;omega
    | succ k ih =>
      have ec := s.causal (ih (by omega))
      have full : Agree (s.eval e.value) d.value k :=
        fun w hw => (ec w hw).trans (close w (by omega))
      intro w hw
      cases w with
      | nil =>
        rw [e.solution.1]
        funext i
        simp [e,reduceSys,drop,reindex,d.solution.1,root]
      | cons a w =>
        change sub e.value a w = drop p (sub d.value a) w
        rw [e.solution.2,d.solution.2]
        have es : (e.step a).eval e.value = drop p ((d.step a).eval (s.eval e.value)) := by
          simp [e,reduceSys,Aff.after_eval,proj]
        rw [es]
        exact (dropLin p).causal ((d.step a).causal full) w (by simpa using hw)
  exact fun w hw => (s.causal (aux m (by omega)) w hw).trans (close w hw)

theorem passPull (t : Test A J) (s : Aff A I J) (y : S A I) :
    Pass (t.pull s) y m ↔ Pass t (s.eval y) m := by
  simp only [Pass,Agree,Test.pull,Aff.eval,t.lin.plus,add]
  apply forall_congr'; intro w; apply forall_congr'; intro _
  simp only [funext_iff,add]
  apply forall_congr'
  intro i
  cases t.rowFn (s.op y) w i <;> cases t.target w i <;> cases t.rowFn s.bias w i <;> decide

theorem passGuard (d : Sys A I) (q : Test A I) (a : A) (h : Pass q d.value (m+1)) :
    Pass (guardTest d q a) d.value m := by
  intro w hw
  funext i
  have he := congrFun (h (a::w) (by simpa)) i
  rw [q.lin.recEq,d.solution.1,d.solution.2,Aff.eval,q.lin.plus] at he
  simp only [guardTest,add,sub]
  simp only [add] at he
  rw [← he]
  simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem passTransfer (t : Test A I) {x y : S A I} (he : Agree x y (m+1)) (ht : Pass t y m) :
    Pass t x m := fun w hw => (t.lin.causal he w (by omega)).trans (ht w hw)

/-- A deliberately loose but computable upper bound. -/
def limit : Nat → Nat → Nat
  | 0,m => m
  | n+1,m => limit n (m*m*m) + 1 + m

theorem sizeNext (d : Sys A (Fin (n+1))) (p : Fin (n+1)) (s : Aff A (Fin n) (Fin (n+1)))
    (hd : ∀ a, Size (d.step a) m) (hs : Size s m) (pos : 1 ≤ m) (a : A) :
    Size ((reduceSys d p s).step a) (m*m*m) := by
  apply ((projSize p).after ((hd a).after hs)).mono
  rw [Nat.one_mul]
  exact Nat.le_mul_of_pos_right _ pos

theorem constantCase (t : Test A I) (ht : Size (asAff t) m)
    (hz : ∀ x, t.rowFn x = zero) (x : S A I) (h : Pass t x m) : t.Holds x := by
  classical
  obtain ⟨M,hm,_,hb,hc⟩ := ht
  unfold Test.Holds; rw [hz]
  funext w i
  cases i
  symm
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨u,hu,e⟩ := shortMode M (Closed.deriv (asAff t).lin hc) _ hb w he
  have he' := congrFun (h u (by omega)) ()
  rw [hz] at he'
  change t.target u () = true at e
  rw [← he'] at e
  contradiction

/-- Explicit finite witness bound for affine derivative systems. -/
theorem linear_bound {L : Type} (d : Sys A (Fin n)) (tests : L → Test A (Fin n))
    (hd : ∀ a, Size (d.step a) m) (ht : ∀ i, Size (asAff (tests i)) m)
    (pass : ∀ i, Pass (tests i) d.value (limit n m)) :
    ∀ i, (tests i).Holds d.value := by
  classical
  induction n generalizing m L with
  | zero =>
    intro i
    apply constantCase _ (ht i) _ _ (pass i)
    intro x
    have e : x = zero := by funext w j;exact Fin.elim0 j
    rw [e,(tests i).lin.zmap]
  | succ n ih =>
    by_cases all : ∀ i x, (tests i).rowFn x = zero
    · intro i
      apply constantCase _ (ht i) (all i)
      intro w hw
      exact pass i w (by rw [limit]; omega)
    rw [Classical.not_forall] at all
    obtain ⟨i,hi⟩ := all
    obtain ⟨q,p,hp,hq,hn,hb⟩ := boundedPivot _ (ht i) hi
    let s := sectionMap q p hp
    let e := reduceSys d p s
    let k := limit n (m*m*m)
    have pos : 1 ≤ m := by
      obtain ⟨M,hm,hz,_⟩ := hq
      have := List.length_pos_of_mem hz
      omega
    have hpass : Pass q d.value (k+1) := hb _ _ (pass i)
    have close : Agree (s.eval e.value) d.value (k+1) := approx q p hp d hpass
    have hs : Size s m := sectionSize _ _ hp hq
    have de : ∀ a, Size (e.step a) (m*m*m) := sizeNext d p s hd hs pos
    let more : Sum L A → Test A (Fin n) := Sum.elim
      (fun l => (tests l).pull s) (fun a => (guardTest d q a).pull s)
    have tm : ∀ j, Size (asAff (more j)) (m*m*m) := by
      intro j; cases j with
      | inl l => exact (pullSize (ht l) hs).mono (Nat.le_mul_of_pos_right _ pos)
      | inr a => exact pullSize (guardSize d q a hq (hd a)) hs
    have pm : ∀ j, Pass (more j) e.value k := by
      intro j; cases j with
      | inl l =>
        apply (passPull (tests l) s _).mpr
        apply passTransfer _ close
        intro w hw
        exact pass l w (by change w.length < k+1+m;omega)
      | inr a =>
        apply (passPull (guardTest d q a) s _).mpr
        exact passTransfer _ close (passGuard d q a hpass)
    have solved := ih e more de tm pm
    apply (reduction q p hp d tests (fun x h => hn x (h i))).mpr
    refine ⟨?_,fun l => solved (.inl l),fun a => solved (.inr a)⟩
    change s.eval (root e.initial) [] = _
    rw [← e.solution.1,← s.atRoot]
    exact (close [] (by simp)).trans d.solution.1

end Spine
#print axioms Spine.linear_bound
