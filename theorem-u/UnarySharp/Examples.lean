import UnarySharp.Upper

/-! Explicit extremizers. Index i generates one block of length 2^i
for i ≤ k. The start k+1 can double the last block, and only the
second grammar has the additional rule S → S T. -/
namespace UnarySharp
namespace Doubling

abbrev Var (k : Nat) := Fin (k+2)

def S (k : Nat) : Var k := ⟨k+1,by omega⟩
def T (k : Nat) : Var k := ⟨k,by omega⟩

def family (k : Nat) (loop : Bool) : Grammar (Var k) where
  vars := List.finRange (k+2)
  cover := List.mem_finRange
  distinct := List.nodup_finRange _
  start := S k
  epsilon := false
  term a := a.val = 0
  unit _ _ := False
  fork a b c := (a.val = b.val+1 ∧ c = b) ∨
    (loop = true ∧ a = S k ∧ b = S k ∧ c = T k)
  rank _ := 0
  acyclic _ _ h := False.elim h

variable {k : Nat} {loop : Bool}

theorem count (k : Nat) (loop : Bool) : (family k loop).vars.length = k+2 := by
  simp [family]

theorem singleton (i : Var k) (hi : i.val ≤ k) :
    ∃ t, (family k loop).Valid i t ∧ t.size = 2^i.val ∧
      ∀ u, (family k loop).Valid i u → u = t := by
  generalize z : i.val = n
  induction n generalizing i with
  | zero =>
    refine ⟨.leaf,z,rfl,?_⟩
    intro u v
    cases u with
    | leaf => rfl
    | unit => exact False.elim v.1
    | fork b c t w =>
      rcases v.1 with ⟨p,_⟩|⟨_,e,_⟩
      · omega
      · subst i; simp only [S] at hi; omega
  | succ n ih =>
    let j : Var k := ⟨n,by omega⟩
    obtain ⟨t,p,len,only⟩ := ih j (by simp only [j];omega) rfl
    refine ⟨.fork j j t t,⟨.inl ⟨z,rfl⟩,p,p⟩,?_,?_⟩
    · rw [Tree.size,len,Nat.pow_succ]; omega
    intro u v
    cases u with
    | leaf =>
      have : i.val = 0 := v
      omega
    | unit => exact False.elim v.1
    | fork b c l r =>
      rcases v.1 with ⟨p',eq⟩|⟨_,e,_⟩
      · have bj : b = j := Fin.ext (by simp only [j]; omega)
        subst c; subst b
        rw [only l v.2.1,only r v.2.2]
      · subst i; simp only [S] at hi; omega

def base (k : Nat) (t : Tree (Var k)) := Tree.fork (T k) (T k) t t
def more (k : Nat) (u t : Tree (Var k)) := Tree.fork (S k) (T k) u t

theorem root_cases {t : Tree (Var k)}
    (only : ∀ u, (family k loop).Valid (T k) u → u = t)
    {w : Tree (Var k)} (v : (family k loop).Valid (S k) w) :
    w = base k t ∨ (loop = true ∧ ∃ u, (family k loop).Valid (S k) u ∧ w = more k u t) := by
  cases w with
  | leaf =>
    have p : k+1 = 0 := v
    omega
  | unit => exact False.elim v.1
  | fork b c l r =>
    rcases v.1 with ⟨p,eq⟩|⟨flag,_,eb,ec⟩
    · have bj : b = T k := Fin.ext (Nat.succ.inj p.symm)
      subst c; subst b
      rw [only l v.2.1,only r v.2.2]
      exact .inl rfl
    · subst b; subst c
      exact .inr ⟨flag,l,v.2.1,by rw [only r v.2.2]; rfl⟩

theorem min_size {w : Tree (Var k)} (v : (family k loop).Valid (S k) w) :
    2*2^k ≤ w.size := by
  obtain ⟨t,_,len,only⟩ := singleton (loop := loop) (T k) (Nat.le_refl k)
  change t.size = 2^k at len
  rcases root_cases only v with eq|⟨_,u,p,eq⟩
  · rw [eq,base,Tree.size];omega
  · rcases root_cases only p with hb | ⟨_,w',_,hu⟩
    · rw [eq,more,Tree.size,hb,base,Tree.size]; omega
    · rw [eq,more,Tree.size,hu,more,Tree.size]; omega

theorem unambiguous (k : Nat) (loop : Bool) : (family k loop).Unambiguous := by
  obtain ⟨t,_,len,only⟩ := singleton (loop := loop) (T k) (Nat.le_refl k)
  change t.size = 2^k at len
  have pos := t.positive
  suffices ∀ n (x y : Tree (Var k)), (family k loop).Valid (S k) x →
      (family k loop).Valid (S k) y → x.size = y.size → x.size = n → x = y from
    fun {x y} u v eq => this _ x y u v eq rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y vx vy sz nx
    rcases root_cases only vx with rfl|⟨_,u,p,rfl⟩ <;>
      rcases root_cases only vy with rfl|⟨_,w,q,rfl⟩
    · rfl
    · have := min_size q
      simp only [base,more,Tree.size] at sz
      omega
    · have := min_size p
      simp only [base,more,Tree.size] at sz
      omega
    · simp only [more,Tree.size] at sz nx
      have e := ih u.size (by omega) u w p q (by omega) rfl
      rw [e]

theorem base_valid {t : Tree (Var k)} (v : (family k loop).Valid (T k) t) :
    (family k loop).Valid (S k) (base k t) := ⟨.inl ⟨rfl,rfl⟩,v,v⟩

theorem accepts_iff {n : Nat} :
    (family k loop).Accepts n ↔ (family k loop).Has (S k) n := by
  simp [Grammar.Accepts,family]

theorem twice (k : Nat) (loop : Bool) : (family k loop).Accepts (2*2^k) := by
  obtain ⟨t,v,len,_⟩ := singleton (loop := loop) (T k) (Nat.le_refl k)
  change t.size = 2^k at len
  exact accepts_iff.mpr ⟨_,base_valid v,by rw [base,Tree.size,len];omega⟩

theorem short {n : Nat} (hn : n < 3*2^k) :
    (family k loop).Accepts n ↔ n = 2*2^k := by
  refine ⟨?_,fun e => e.symm ▸ twice k loop⟩
  obtain ⟨t,_,len,only⟩ := singleton (loop := loop) (T k) (Nat.le_refl k)
  change t.size = 2^k at len
  intro v
  obtain ⟨w,p,rfl⟩ := accepts_iff.mp v
  rcases root_cases only p with rfl|⟨_,u,q,rfl⟩
  · rw [base,Tree.size];omega
  · have := min_size q
    simp only [more,Tree.size] at hn
    omega

theorem different (k : Nat) :
    ¬ ((family k false).Accepts (3*2^k) ↔ (family k true).Accepts (3*2^k)) := by
  obtain ⟨t,v,len,_⟩ := singleton (loop := true) (T k) (Nat.le_refl k)
  change t.size = 2^k at len
  have longer : (family k true).Accepts (3*2^k) :=
    accepts_iff.mpr ⟨more k (base k t) t,⟨.inr ⟨rfl,rfl,rfl,rfl⟩,base_valid v,v⟩,
      by simp only [more,base,Tree.size];omega⟩
  intro eq
  obtain ⟨w,p,sz⟩ := accepts_iff.mp (eq.mpr longer)
  obtain ⟨u,_,lu,only⟩ := singleton (loop := false) (T k) (Nat.le_refl k)
  change u.size = 2^k at lu
  rcases root_cases only p with rfl|⟨bad,_⟩
  · rw [base,Tree.size] at sz
    have := u.positive
    omega
  · contradiction

end Doubling
end UnarySharp
