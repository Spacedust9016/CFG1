import Leading

/-! Finite covering by coordinatewise comparison. The direct proof
partitions failures to dominate a chosen point into finitely many
slices, each with one fewer free coordinate. -/
namespace Branch.Leading
variable {X N : Type}

def Below (f : N → X → Nat) (ks : List N) (s t : X) :=
  ∀ a ∈ ks, f a s ≤ f a t

theorem dickson [DecidableEq N] (f : N → X → Nat) (P : X → Prop) (ks : List N) :
    ∃ ss : List X, (∀ s ∈ ss, P s) ∧ ∀ t, P t → ∃ s ∈ ss, Below f ks s t := by
  classical
  suffices go : ∀ n, ∀ l : List N, l.length = n → ∀ Q : X → Prop,
      ∃ ss : List X, (∀ s ∈ ss, Q s) ∧ ∀ t, Q t → ∃ s ∈ ss, Below f l s t from
    go _ ks rfl P
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l len Q
    by_cases nonempty : ∃ x, Q x
    · obtain ⟨x,hx⟩ := nonempty
      let slices := l.flatMap fun a => (List.range (f a x)).map (fun i => (a,i))
      have slicemem (a : N) (i : Nat) : (a,i) ∈ slices ↔ a ∈ l ∧ i < f a x := by
        simp [slices]
      have part (b : N × Nat) : ∃ ss : List X, b ∈ slices →
          (∀ s ∈ ss, Q s) ∧ ∀ t, Q t → f b.1 t = b.2 → ∃ s ∈ ss, Below f l s t := by
        obtain ⟨a,i⟩ := b
        by_cases h : (a,i) ∈ slices
        · have ha := ((slicemem a i).mp h).1
          have lt : (l.erase a).length < n := by
            have e : 0 < l.length := List.length_pos_of_mem ha
            rw [List.length_erase_of_mem ha];omega
          obtain ⟨ss,sub,cov⟩ := ih _ lt _ rfl (fun s => Q s ∧ f a s = i)
          refine ⟨ss,fun _ => ⟨fun s hs => (sub s hs).1,?_⟩⟩
          intro t ht e
          obtain ⟨s,hs,hst⟩ := cov t ⟨ht,e⟩
          refine ⟨s,hs,?_⟩
          intro k hk
          by_cases ek : k = a
          · subst k;exact Nat.le_of_eq ((sub s hs).2.trans e.symm)
          · exact hst k ((List.mem_erase_of_ne ek).mpr hk)
        · exact ⟨[],fun e => False.elim (h e)⟩
      let pick := fun b => Classical.choose (part b)
      refine ⟨x :: slices.flatMap pick,?_,?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|h
        · exact hx
        obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp h
        exact (Classical.choose_spec (part b) hb).1 s e
      · intro t ht
        by_cases ok : Below f l x t
        · exact ⟨x,by simp,ok⟩
        simp only [Below,Classical.not_forall,Nat.not_le] at ok
        obtain ⟨a,ha,lt⟩ := ok
        have mem := (slicemem a (f a t)).mpr ⟨ha,lt⟩
        obtain ⟨s,hs,e⟩ := (Classical.choose_spec (part _) mem).2 t ht rfl
        exact ⟨s,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mem,hs⟩),e⟩
    · exact ⟨[],by simp,fun t ht => False.elim (nonempty ⟨t,ht⟩)⟩

variable [DecidableEq N]
def earlier : List N → List N → List N → Prop
  | [],_,_ => False
  | a::l,s,t => s.count a < t.count a ∨ (s.count a = t.count a ∧ earlier l s t)

theorem earlier_trans (l s t u : List N) (e : earlier l s t) (h : earlier l t u) :
    earlier l s u := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [earlier] at e h ⊢
    rcases e with e|⟨e,es⟩ <;> rcases h with h|⟨h,hs⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨e.trans h,ih es hs⟩

theorem equal_counts (l s t : List N) :
    (¬earlier l s t ∧ ¬earlier l t s) ↔ ∀ a ∈ l, s.count a = t.count a := by
  induction l with
  | nil => simp [earlier]
  | cons a l ih =>
    rw [List.forall_mem_cons,← ih,earlier,earlier]
    constructor
    · intro h
      have ex : s.count a = t.count a := Nat.le_antisymm
        (Nat.le_of_not_lt (fun x => h.2 (.inl x))) (Nat.le_of_not_lt (fun x => h.1 (.inl x)))
      exact ⟨ex,fun x => h.1 (.inr ⟨ex,x⟩),fun x => h.2 (.inr ⟨ex.symm,x⟩)⟩
    · rintro ⟨e,h,k⟩;simp [e,h,k]

def counts (l : List N) : Order N where
  lt := earlier l
  irr s := ((equal_counts l s s).mpr (by simp)).1
  trans := earlier_trans _ _ _ _
  ctx x y := by
    intro s t e
    induction l with
    | nil => contradiction
    | cons a l ih =>
      rw [earlier] at e ⊢
      simp only [List.count_append]
      rcases e with lt|⟨eq,es⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega,ih es⟩
  least := by
    intro P h
    induction l generalizing P with
    | nil => obtain ⟨s,hs⟩ := h;exact ⟨s,hs,by simp [earlier]⟩
    | cons a l ih =>
      obtain ⟨s,hs,lo⟩ := minimum P (List.count a) h
      obtain ⟨t,⟨ht,eq⟩,k⟩ := ih (fun u => P u ∧ u.count a = s.count a) ⟨s,hs,rfl⟩
      refine ⟨t,ht,?_⟩
      intro u hu e
      rw [earlier] at e
      rcases e with lt|⟨et,el⟩
      · have := lo u hu;omega
      · exact k u ⟨hu,et.trans eq⟩ el

theorem respect_counts (l s t u : List N) (e : Tie (counts l) s t)
    (h : earlier l u s) : earlier l u t := by
  have same := (equal_counts l s t).mp e
  clear e
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [earlier] at h ⊢
    rw [← same a (by simp)]
    exact h.imp_right (fun k => ⟨k.1,ih k.2 (fun i hi => same i (List.mem_cons_of_mem _ hi))⟩)

theorem complement (s t : List N) (h : ∀ i, s.count i ≤ t.count i) :
    ∃ u, (u ++ s).Perm t := by
  induction s generalizing t with
  | nil => exact ⟨t,by simp⟩
  | cons a s ih =>
    have ha := h a
    rw [List.count_cons_self] at ha
    have mem : a ∈ t := List.count_pos_iff.mp (by omega)
    obtain ⟨u,hu⟩ := ih (t.erase a) (by
      intro i;have := h i
      rw [List.count_erase]
      rw [List.count_cons] at this
      omega)
    refine ⟨u, List.perm_iff_count.mpr ?_⟩
    intro i
    have e := List.perm_iff_count.mp hu i
    have m := List.perm_iff_count.mp (List.perm_cons_erase mem) i
    rw [List.count_append,List.count_cons]
    rw [List.count_append] at e
    rw [List.count_cons] at m
    omega

theorem coverage (ks : List N) (all : ∀ i, i ∈ ks) {A : Type} (G : Grammar N A) :
    Covered (counts ks) G := by
  obtain ⟨ss,sub,cov⟩ := dickson List.count (Lead G (counts ks)) ks
  refine ⟨ss,sub,?_⟩
  intro t ht
  obtain ⟨s,hs,h⟩ := cov _ ht
  obtain ⟨u,hu⟩ := complement s t (fun i => h i (all i))
  refine ⟨s,hs,u,[],?_⟩
  rw [List.append_nil]
  exact (equal_counts ks _ _).mpr (fun i _ => List.perm_iff_count.mp hu i)
end Branch.Leading
#print axioms Branch.Leading.coverage
