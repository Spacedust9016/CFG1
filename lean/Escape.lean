import DerivativeGuard
import Block

/-! The obstruction on an infinite input. An ancestor may be used
as an unguarded fact after its derivative has been taken. A failure
therefore needs more than infinitely many different residuals. -/
namespace Branch.Adic
variable {N A : Type} {rs fs ps qs : List (Poly N)} {p q : Poly N}

theorem Link.rebase (h : Link fs qs p [])
    (facts : ∀ r ∈ fs, Link rs ps r []) (calls : ∀ r ∈ qs, r ∈ ps) :
    Link rs ps p [] := by
  obtain ⟨u,hu,m⟩ := h
  have h1 : Link rs ps (combine qs u) [] := by
    apply Link.close
    intro t ht
    cases d : qs[t.index]? with
    | none => exact Link.refl _ _ _
    | some r =>
      apply Link.call (calls r (List.mem_of_getElem? d))
      have s := hu t ht
      cases e : t.before <;> cases f : t.after <;> simp [guard,e,f] at s ⊢
  have h2 := Delay.ideal_link facts m.zeroDiff
  exact (Link.diff h2).trans h1

theorem Link.fact (h : p ∈ rs) : Link rs ps p [] :=
  .ofMod (.row (by simpa using h))

theorem Guarded.lift (h : Guarded rs qs)
    (sub : ∀ r ∈ qs, r ∈ ps) (r) (hr : r ∈ qs) : Link rs ps r [] :=
  Link.rebase (h r hr) (fun _ m => .fact m) sub

theorem Guarded.merge (h : Guarded rs qs) (k : Guarded rs ps) :
    Guarded rs (qs++ps) := by
  apply Link.done
  intro r hr
  exact (List.mem_append.mp hr).elim (h.lift (fun _ m => List.mem_append_left _ m) r)
    (k.lift (fun _ m => List.mem_append_right _ m) r)

theorem Guarded.admit (h : Guarded rs qs) (e : Link rs qs p []) : HasGuard rs p := by
  refine ⟨p::qs,rfl,Link.done ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with eq|m
  · subst r;exact e.rebase (fun _ m => .fact m) (fun _ k => List.mem_cons_of_mem _ k)
  · exact h.lift (fun _ k => List.mem_cons_of_mem _ k) r m

theorem HasGuard.fact (h : p ∈ rs) : HasGuard rs p :=
  ⟨[p],rfl,Link.done (by intro r hr;obtain rfl := List.mem_singleton.mp hr;exact .fact h)⟩

theorem HasGuard.more (h : HasGuard rs p) (sub : ∀ r ∈ rs, r ∈ fs) : HasGuard fs p := by
  obtain ⟨qs,head,k⟩ := h
  exact ⟨qs,head,Link.done (fun r m => Link.rebase (k r m)
    (fun _ e => .fact (sub _ e)) (fun _ e => e))⟩

theorem HasGuard.add (h : HasGuard rs p) (k : HasGuard rs q) : HasGuard rs (p++q) := by
  obtain ⟨xs,hx,u⟩ := h
  obtain ⟨ys,hy,v⟩ := k
  exact (u.merge v).admit
    ((u.lift (fun _ m => List.mem_append_left _ m) p (List.mem_of_mem_head? hx)).plus
      (v.lift (fun _ m => List.mem_append_right _ m) q (List.mem_of_mem_head? hy)))

theorem HasGuard.strip (h : HasGuard rs (p++q)) (k : HasGuard rs q) : HasGuard rs p :=
  Delay.formal_guard (h.add k) (by intro f;simp [sum_append,Bool.xor_assoc])

theorem HasGuard.rest (h : HasGuard rs (p++q)) (k : HasGuard rs p) : HasGuard rs q :=
  Delay.formal_guard (h.add k) (by
    intro f;simp [sum_append,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm])

namespace Escape

theorem collect (l : List A) (f : A → Poly N) (h : ∀ a ∈ l, HasGuard rs (f a)) :
    ∃ ps, Guarded rs ps ∧ ∀ a ∈ l, f a ∈ ps := by
  induction l with
  | nil => exact ⟨[],by simp [Guarded],by simp⟩
  | cons a l ih =>
    obtain ⟨xs,head,k⟩ := h a (by simp)
    obtain ⟨ys,g,mem⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨xs++ys,k.merge g,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|m
    · exact List.mem_append_left _ (List.mem_of_mem_head? head)
    · exact List.mem_append_right _ (mem b m)

/-- Proof by cases on the next letter. All the subproofs may use
the parent for free, since reaching them already consumed a letter. -/
theorem assemble (G : Grammar N A) (τ : A → N) (abc : List A)
    (ns : List N) (full : ∀ x, x ∈ ns)
    (sub : ∀ r ∈ rows G τ abc ns, r ∈ rs) (ep : nullable p = false)
    (branches : ∀ a ∈ abc, HasGuard (p::rs) (deriv G a p)) : HasGuard rs p := by
  obtain ⟨qs,g,m⟩ := collect abc (fun a => deriv G a p) branches
  have root : Link rs (p::qs) p [] := by
    have e := unfold_mod G τ abc ns full p ep
    have left : Link rs (p::qs) (p ++ expand G τ abc p) [] :=
      Delay.ideal_link (fun _ k => .fact (sub _ k)) e.zeroDiff
    apply (Link.diff left).trans
    apply Link.close;intro a ha
    simpa [inside] using Link.call (rs := rs) (List.mem_cons_of_mem p (m a ha)) [τ a] []
      (.inl (by simp))
  refine ⟨p::qs,rfl,Link.done ?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with e|k
  · subst r;exact root
  apply Link.rebase (g r k) _ (fun _ v => List.mem_cons_of_mem _ v)
  intro y hy
  rcases List.mem_cons.mp hy with e|u
  · subst y;exact root
  · exact .fact u

/-- Facts are the defining equations and all strictly earlier
residuals on this path, in reverse order. -/
structure Path (G : Grammar N A) (rs : List (Poly N)) (p : Poly N) where
  input : Nat → A
  atDepth : Nat → Poly N
  facts : Nat → List (Poly N)
  start : atDepth 0 = p
  base : facts 0 = rs
  step : ∀ n, atDepth (n+1) = deriv G (input n) (atDepth n)
  save : ∀ n, facts (n+1) = atDepth n :: facts n

variable {G : Grammar N A}

def Fresh (b : Path G rs p) := ∀ n, ¬ HasGuard (b.facts n) (b.atDepth n)

def Escapes (b : Path G rs p) :=
  ∀ d, ∃ k, ∀ n, k ≤ n → ∀ q, Block.Small d q →
    ¬HasGuard (b.facts n) (b.atDepth n ++ q)

theorem build (G : Grammar N A) (τ : A → N) (abc : List A)
    (ns : List N) (full : ∀ x, x ∈ ns) (hp : Vanish G p)
    (bad : ¬HasGuard (rows G τ abc ns) p) :
    ∃ b : Path G (rows G τ abc ns) p, Fresh b := by
  classical
  let es := rows G τ abc ns
  let State := {z : Poly N × List (Poly N) //
    Vanish G z.1 ∧ (∀ r ∈ es, r ∈ z.2) ∧ ¬ HasGuard z.2 z.1}
  have choice (z : State) : ∃ a, ¬ HasGuard (z.val.1::z.val.2) (deriv G a z.val.1) := by
    apply Classical.byContradiction;intro no
    apply z.property.2.2
    apply assemble G τ abc ns full z.property.2.1 (z.property.1 [])
    intro a _
    exact Classical.byContradiction (fun h => no ⟨a,h⟩)
  let read := fun z => Classical.choose (choice z)
  let next := fun z : State =>
    (⟨(deriv G (read z) z.val.1,z.val.1::z.val.2),by
      refine ⟨?_,fun _ m => List.mem_cons_of_mem _ (z.property.2.1 _ m),
        Classical.choose_spec (choice z)⟩
      intro w;rw [sem_deriv];exact z.property.1 (read z::w)⟩ : State)
  let init : State := ⟨(p,es),hp,fun _ m => m,bad⟩
  let seq : Nat → State := Nat.rec init (fun _ z => next z)
  exact ⟨⟨fun n => read (seq n),fun n => (seq n).val.1,fun n => (seq n).val.2,
    rfl,rfl,fun _ => rfl,fun _ => rfl⟩,fun n => (seq n).property.2.2⟩

end Escape
end Branch.Adic

namespace Branch.Adic.Escape
variable {N A : Type} {G : Grammar N A} {rs : List (Poly N)} {p : Poly N}

theorem Path.monotone (b : Path G rs p) (i j : Nat) (le : i ≤ j) :
    ∀ r ∈ b.facts i, r ∈ b.facts j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i;exact fun _ m => m
  | succ j ih =>
    by_cases e : i = j+1
    · subst i;exact fun _ m => m
    intro r m;rw [b.save];exact List.mem_cons_of_mem _ (ih (by omega) r m)

/-- Over the finite field there are only finitely many XORs
of bounded degree after duplicate removal. Once such an XOR
has been proved, it stays proved along the path. -/
theorem escape (ns : List N) (full : ∀ x, x ∈ ns) (b : Path G rs p) (h : Fresh b) :
    Escapes b := by
  classical
  intro d
  let l := wordsTo ns d
  let candidates := wordsTo l l.length
  let stable := fun q n => (∃ m, HasGuard (b.facts m) q) → HasGuard (b.facts n) q
  have each (q) (_ : q ∈ candidates) : ∃ k, ∀ n, k ≤ n → stable q n := by
    by_cases e : ∃ m, HasGuard (b.facts m) q
    · obtain ⟨m,hm⟩ := e
      exact ⟨m,fun n le _ => hm.more (b.monotone m n le)⟩
    · exact ⟨0,fun _ _ a => False.elim (e a)⟩
  obtain ⟨k,hk⟩ := uniform candidates stable each
  refine ⟨k,?_⟩
  intro n le q small e
  have sm := Block.norm_small small
  have sub : ∀ t ∈ norm q, t ∈ l := fun t ht =>
    words_cover ns t d (sm _ ht) (fun x _ => full x)
  have mem : norm q ∈ candidates :=
    words_cover l _ _ (Block.cardinal _ _ (norm_nodup q) sub) sub
  have now : HasGuard (b.facts (n+1)) q :=
    (e.more (b.monotone n _ (Nat.le_succ _))).rest
      (.fact (by rw [b.save];simp))
  have prior := hk n le _ mem ⟨n+1,Delay.formal_guard now (norm_sum q)⟩
  exact h n (e.strip (Delay.formal_guard prior (fun f => (norm_sum q f).symm)))

/-- Exact obstruction for the original, unrestricted augmented
grammar. No input restrictions on pushes, alphabets or ambiguity.
The polynomial p may be any finite XOR of stacks. -/
theorem failure_iff [DecidableEq A] (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (p : Poly (N ⊕ A)) :
    ¬Compressible (equations G abc ns) p ↔
      Vanish (extend G) p ∧
      ∃ b : Path (extend G) (equations G abc ns) p, Escapes b := by
  classical
  have cov := cover ns abc full all
  have eq := kernel_closure _ _ (literal G) abc nd all _ cov p
  constructor
  · intro fail
    have v : Vanish (extend G) p :=
      Classical.byContradiction (fun no => fail (fun h => False.elim (no (eq.mpr h))))
    obtain ⟨b,h⟩ := build (extend G) Sum.inr abc _ cov v (fun g => fail (fun _ => g))
    exact ⟨v,b,escape _ cov b h⟩
  · rintro ⟨v,b,grow⟩ h
    have proved (n : Nat) : HasGuard (equations G abc ns) (b.atDepth n) := by
      induction n with
      | zero => rw [b.start];exact h (eq.mp v)
      | succ n ih => rw [b.step];exact Delay.derivative G abc nd all ns full _ ih
    obtain ⟨k,hk⟩ := grow 0
    apply hk k (Nat.le_refl k) [] (by simp [Block.Small])
    rw [List.append_nil]
    apply (proved k).more
    intro r hr;exact b.monotone 0 k (Nat.zero_le _) r (by rw [b.base];exact hr)

end Branch.Adic.Escape
#print axioms Branch.Adic.Escape.assemble
#print axioms Branch.Adic.Escape.failure_iff

namespace Branch.Adic.Escape
variable {N A : Type}

/-- A sufficient condition using ordinary polynomial reduction alone.
There is no common bound on the inputs, on the gaps between returns,
or on the sizes of the intermediate stacks. Even the degree bound d
may depend on the whole infinite input. -/
theorem recurrent [DecidableEq A] (G : Grammar N A)
    (abc : List A) (nd : abc.Nodup) (all : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ x, x ∈ ns) (p : Poly (N ⊕ A))
    (returns : ∀ b : Path (extend G) (equations G abc ns) p,
      ∃ d, ∀ k, ∃ n, k ≤ n ∧ ∃ q, Block.Small d q ∧ Modulo (b.facts n) (b.atDepth n) q) :
    Compressible (equations G abc ns) p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,b,h⟩ := (failure_iff G abc nd all ns full p).mp no
  obtain ⟨d,back⟩ := returns b
  obtain ⟨k,never⟩ := h d
  obtain ⟨n,le,q,small,reduce⟩ := back k
  apply never n le q small
  refine ⟨[b.atDepth n ++ q],rfl,Link.done ?_⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact .ofMod reduce.zeroDiff

end Branch.Adic.Escape
#print axioms Branch.Adic.Escape.recurrent
