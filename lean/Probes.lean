import Compression
import Predict

namespace Branch.Factor
open Adic
variable {N I A : Type} {G : Grammar N A} {R : I → Poly N}

def ask (G : Grammar N A) (p : Poly N) (b : List A) :=
  b.flatMap (fun a => deriv G a p)

def Resolved (G : Grammar N A) (R : I → Poly N) (p : Poly N) (b : List A) :=
  ∃ r, Chunk R r ∧ ∀ f, sum (ask G p b) f = sum r f

def Reads (bs : List (List A)) (a : A) := ∀ f, sum bs (fun b => sum b f) = f a

/-- The change of letter basis may depend on the two current heads. -/
def Probes (G : Grammar N A) (R : I → Poly N) :=
  ∀ i j a, ∃ bs, Reads bs a ∧
    ∀ b ∈ bs, Resolved G R (R i) b ∧ Resolved G R (R j) b

theorem blank (G : Grammar N A) (R : I → Poly N) (b : List A) : Resolved G R [] b := by
  refine ⟨[],.inl rfl,?_⟩
  intro f;simp [ask,deriv,sum_bind,sum,sum_zero]

theorem both {p q : Poly N} (pr : Probes G R) (hp : Head R p) (hq : Head R q)
    (a : A) : ∃ bs, Reads bs a ∧ ∀ b ∈ bs, Resolved G R p b ∧ Resolved G R q b := by
  rcases hp with rfl|⟨i,rfl⟩ <;> rcases hq with rfl|⟨j,rfl⟩
  · exact ⟨[[a]],by intro f;simp [sum],fun b _ => ⟨blank G R b,blank G R b⟩⟩
  · obtain ⟨bs,h,k⟩ := pr j j a
    exact ⟨bs,h,fun b hb => ⟨blank G R b,(k b hb).2⟩⟩
  · obtain ⟨bs,h,k⟩ := pr i i a
    exact ⟨bs,h,fun b hb => ⟨(k b hb).1,blank G R b⟩⟩
  · exact pr i j a

theorem read_mul {p r : Poly N} {b : List A}
    (h : nullable p = false) (hr : ∀ f, sum (ask G p b) f = sum r f)
    (u : Poly N) (w : List A) :
    sem G (times r u) w = sum b (fun a => sem G (times p u) (a::w)) := by
  unfold sem
  rw [sum_times,← hr,ask,sum_bind]
  apply sum_congr
  intro a _
  rw [← sum_times _ u (fun s => run G s w),← deriv_mul G p u a _ h]
  exact congrFun (sem_deriv G (times p u) a) w

theorem from_probes (pos : Proper R) (pr : Probes G R) : Splits G R := by
  classical
  intro p q hp hq a
  obtain ⟨bs,h,k⟩ := both pr hp hq a
  have choosePair (b : List A) : ∃ c : Pair N, b ∈ bs →
      Chunk R c.1 ∧ Chunk R c.2 ∧
      (∀ f, sum (ask G p b) f = sum c.1 f) ∧ (∀ f, sum (ask G q b) f = sum c.2 f) := by
    by_cases hb : b ∈ bs
    · obtain ⟨⟨r,rl,el⟩,⟨s,rr,er⟩⟩ := k b hb
      exact ⟨(r,s),fun _ => ⟨rl,rr,el,er⟩⟩
    · exact ⟨([],[]),fun h => False.elim (hb h)⟩
  let pair := fun b => Classical.choose (choosePair b)
  have ok := fun b => Classical.choose_spec (choosePair b)
  refine ⟨bs.map pair,?_,?_,?_⟩
  · intro f;rw [sum_map,← h (fun x => sum (deriv G x p) f)]
    apply sum_congr;intro b hb
    simpa only [ask,sum_bind,pair] using (ok b hb).2.2.1 f
  · intro f;rw [sum_map,← h (fun x => sum (deriv G x q) f)]
    apply sum_congr;intro b hb
    simpa only [ask,sum_bind,pair] using (ok b hb).2.2.2 f
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,r,x,y⟩ := ok b hb
    refine ⟨l,r,?_⟩
    intro u v e;funext w
    exact (read_mul (hp.null pos) x u w).trans (by rw [e,← read_mul (hq.null pos) y])

def atom (i : N) : Poly N := [[i]]
theorem atoms (s : List N) : stack atom s = [s] := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [stack,ih,times,atom]

theorem atomic (s : List N) : Chunk atom [s] := .inr ⟨s,(atoms s).symm⟩
theorem proper_atoms : Proper (atom (N := N)) := fun _ => rfl

theorem resolve_atom [DecidableEq N] (G : Grammar N A) (i : N) (b : List A)
    (r : Poly N) (len : r.length ≤ 1)
    (h : matchPoly (ask G (atom i) b) r = true) :
    Resolved G atom (atom i) b := by
  refine ⟨r,?_,matching h⟩
  cases r with
  | nil => exact .inl rfl
  | cons s t =>
    cases t with
    | nil => exact atomic _
    | cons u t => simp at len

def Simple (G : Grammar N A) := ∀ i a, (G i a).length ≤ 1

theorem simple_probes (h : Simple G) : Probes G atom := by
  have easy (i : N) (a : A) : Resolved G atom (atom i) [a] := by
    refine ⟨G i a,?_,?_⟩
    · have len := h i a
      cases e : G i a with
      | nil => exact .inl rfl
      | cons s t =>
        cases t with
        | nil => exact atomic _
        | cons u t => simp [e] at len
    · intro f; simp [ask,deriv,atom,step]
  intro i j a
  refine ⟨[[a]],by intro f;simp [sum],?_⟩
  intro b hb
  rw [List.mem_singleton] at hb;subst b
  exact ⟨easy i a,easy j a⟩

theorem simple_unique (h : Simple G) (s : List N) : Unique G s :=
  predicted _ (fun i a _ => Nat.le_trans (List.length_filter_le _ _) (h i a)) s

theorem simple_compress [DecidableEq N] [DecidableEq A] (h : Simple G)
    (abc : List A) (nd : abc.Nodup) (letters : ∀ a, a ∈ abc)
    (ns : List N) (full : ∀ i, i ∈ ns) (s t : List N) :
    Compressible (equations G abc ns) [embed s,embed t] :=
  compress proper_atoms (from_probes proper_atoms (simple_probes h))
    ns full abc nd letters ns full s t (atomic s) (atomic t)

end Branch.Factor
#print axioms Branch.Factor.from_probes
#print axioms Branch.Factor.simple_compress
