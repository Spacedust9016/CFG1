import Cancel

/-! A leading-term criterion for finite generation. We allow two words
to tie, provided a finite set of known equations identifies all ties.
Only leading words of true dependencies need a finite covering family. -/
namespace Branch.Leading
variable {X N A : Type}

theorem minimum (P : X → Prop) (f : X → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  obtain ⟨x,hx⟩ := h
  suffices aux : ∀ n, ∀ z, P z → f z = n → ∃ u, P u ∧ ∀ y, P y → f u ≤ f y from
    aux _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hz e
    by_cases d : ∃ y, P y ∧ f y < n
    · obtain ⟨y,hy,lt⟩ := d;exact ih _ lt y hy rfl
    · exact ⟨z,hz,fun y hy => Nat.le_of_not_lt (fun lt => d ⟨y,hy,by omega⟩)⟩

structure Order (N : Type) where
  lt : List N → List N → Prop
  irr : ∀ s, ¬lt s s
  trans : ∀ {s t u}, lt s t → lt t u → lt s u
  ctx : ∀ l r, ∀ {s t}, lt s t → lt (l++s++r) (l++t++r)
  least : ∀ P : List N → Prop, (∃ s, P s) → ∃ s, P s ∧ ∀ t, P t → ¬lt t s

variable {o : Order N} {G : Grammar N A} {rs : List (Poly N)}

def Tie (o : Order N) (s t : List N) := ¬o.lt s t ∧ ¬o.lt t s

def Ties (o : Order N) (rs : List (Poly N)) :=
  ∀ s t, Tie o s t → Modulo rs [s] [t]

def Lead (G : Grammar N A) (o : Order N) (s : List N) :=
  ∃ q, (∀ t ∈ q, o.lt t s) ∧ sem G [s] = sem G q

def Bad (G : Grammar N A) (rs : List (Poly N)) (p : Poly N) :=
  Vanish G p ∧ ¬ Modulo rs p []

theorem max_term (o : Order N) (p : Poly N) (ne : p ≠ []) :
    ∃ s ∈ p, ∀ t ∈ p, ¬o.lt s t := by
  classical
  induction p with
  | nil => contradiction
  | cons x l ih =>
    by_cases z : l = []
    · subst l; exact ⟨x,by simp,by simp [o.irr]⟩
    obtain ⟨s,hs,k⟩ := ih z
    by_cases e : o.lt s x
    · refine ⟨x,by simp,?_⟩
      intro t ht;rcases List.mem_cons.mp ht with rfl|h
      · exact o.irr _
      · exact fun u => k t h (o.trans e u)
    · refine ⟨s,List.mem_cons_of_mem _ hs,?_⟩
      intro t ht;rcases List.mem_cons.mp ht with rfl|h
      · exact e
      · exact k t h

theorem pick (rs : List (Poly N)) (s : List N) {p : Poly N} (h : s ∈ p) :
    ∃ q, (∀ t ∈ q, t ∈ p) ∧ q.length < p.length ∧ Modulo rs p (s::q) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  refine ⟨l++r,?_,by simp,Modulo.formal ?_⟩
  · intro t ht;simp at ht ⊢;exact ht.imp_right Or.inr
  · intro f;rw [sum_append,sum,sum,sum_append,Bool.xor_left_comm]

theorem transfer {p q : Poly N} (ok : ∀ r ∈ rs, Vanish G r) (h : Bad G rs p)
    (e : Modulo rs p q) : Bad G rs q :=
  ⟨fun w => by rw [← e.sound G ok];exact h.1 w,fun k => h.2 (e.trans k)⟩

def Obstruction (G : Grammar N A) (o : Order N) (rs : List (Poly N)) (s : List N) :=
  ∃ q, (∀ t ∈ q, o.lt t s) ∧ Bad G rs (s::q)

/-- Remove tied pairs until there is a unique leading term. -/
theorem obstruction (ties : Ties o rs) (ok : ∀ r ∈ rs, Vanish G r)
    (p : Poly N) (bad : Bad G rs p) : ∃ s ∈ p, Obstruction G o rs s := by
  classical
  suffices aux : ∀ n, ∀ q : Poly N, q.length = n → Bad G rs q → ∃ s ∈ q, Obstruction G o rs s
    from aux _ p rfl bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l len h
    obtain ⟨s,hs,top⟩ := max_term o l (by intro e;subst l;exact h.2 (.refl _ _))
    obtain ⟨q,sub,lt,e⟩ := pick rs s hs
    have hq := transfer ok h e
    by_cases low : ∀ t ∈ q, o.lt t s
    · exact ⟨s,hs,q,low,hq⟩
    simp only [Classical.not_forall] at low
    obtain ⟨t,ht,no⟩ := low
    obtain ⟨r,sub',lt',e'⟩ := pick rs t ht
    have mod : Modulo rs (s::q) r :=
      ((ties s t ⟨top t (sub _ ht),no⟩).plus e').trans
        (.formal (fun f => by simp [sum,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]))
    obtain ⟨u,hu,z⟩ := ih _ (by show r.length < n;omega) r rfl (transfer ok hq mod)
    exact ⟨u,sub _ (sub' _ hu),z⟩

theorem sem_head {s : List N} {q : Poly N} (h : Vanish G (s::q)) :
    sem G [s] = sem G q := by
  rw [sem_single]
  funext w
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ (h w)

theorem sufficient (ties : Ties o rs) (ok : ∀ r ∈ rs, Vanish G r)
    (reduce : ∀ s, Lead G o s → ∃ r, (∀ t ∈ r, o.lt t s) ∧ Modulo rs [s] r) :
    FiniteBasis G := by
  classical
  refine ⟨rs,ok,?_⟩
  intro p zero
  suffices m : Modulo rs p [] by
    obtain ⟨u,h⟩ := m;exact ⟨u,fun f => by simpa [sum] using h f⟩
  apply Classical.byContradiction;intro no
  obtain ⟨s,_,bad⟩ := obstruction ties ok p ⟨zero,no⟩
  obtain ⟨x,⟨q,hq,b⟩,lo⟩ := o.least (Obstruction G o rs) ⟨s,bad⟩
  obtain ⟨r,hr,sub⟩ := reduce x ⟨q,hq,sem_head b.1⟩
  have br : Bad G rs (r++q) := transfer ok b (sub.plus (.refl _ q))
  obtain ⟨u,hu,bu⟩ := obstruction ties ok _ br
  exact lo u bu ((List.mem_append.mp hu).elim (hr _) (hq _))

/-- The coverage condition only concerns leading stacks. -/
def Covered (o : Order N) (G : Grammar N A) :=
  ∃ ss : List (List N), (∀ s ∈ ss, Lead G o s) ∧
    ∀ t, Lead G o t → ∃ s ∈ ss, ∃ l r, Tie o (l++s++r) t

theorem finite_basis (seeds : List (Poly N)) (valid : ∀ p ∈ seeds, Vanish G p)
    (ties : ∀ rs : List (Poly N), (∀ p ∈ seeds, p ∈ rs) → Ties o rs)
    (respect : ∀ s t u, Tie o s t → o.lt u s → o.lt u t)
    (cover : Covered o G) : FiniteBasis G := by
  classical
  obtain ⟨ss,hs,hc⟩ := cover
  have get (s) : ∃ q, s ∈ ss → (∀ t ∈ q, o.lt t s) ∧ sem G [s] = sem G q := by
    by_cases h : s ∈ ss
    · obtain ⟨q,lo,e⟩ := hs s h
      exact ⟨q,fun _ => ⟨lo,e⟩⟩
    · exact ⟨[],fun e => False.elim (h e)⟩
  let rhs := fun s => Classical.choose (get s)
  let rs := seeds ++ ss.map fun s => s :: rhs s
  have eq := ties rs (fun _ hp => List.mem_append_left _ hp)
  apply sufficient eq
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact valid p h
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp h
    have e : sem G [s] = sem G (rhs s) := (Classical.choose_spec (get s) hs').2
    rw [sem_single] at e
    intro w;rw [sem_cons,e,sx,Bool.xor_self]
  · intro t ht
    obtain ⟨s,h,l,r,tie⟩ := hc t ht
    refine ⟨inside l (rhs s) r,?_,(eq _ _ tie).symm.trans (Modulo.replace _ _ _ _ ?_)⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact respect _ _ _ tie (o.ctx l r ((Classical.choose_spec (get s) h).1 v hv))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩)
end Branch.Leading
#print axioms Branch.Leading.finite_basis
