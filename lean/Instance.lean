import Lift
import Grammar
namespace Spine.Lift
variable {A I J : Type} {n : Nat}

structure Sized (t : Aff A I J) where
  m : Nat
  cert : Size t m

def answer (abc : List A) (full : ∀ a, a ∈ abc) (s : S A Unit) (m : Nat)
    (h : ∀ w, s w () = true → ∃ v : List A, v.length < m ∧ s v () = true) :
    Answer s :=
  match lookup (fun w => s w () = true) (shortWords abc m) with
  | .found w hw => .on w hw
  | .absent no => .off (by
      funext w i
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨v,hv,he⟩ := h w e
      exact no v ((shortWords_spec abc full v).mpr hv) he)

def finiteBackend (abc : List A) (full : ∀ a, a ∈ abc) : Backend A where
  Code := Sized
  bias q c := answer abc full q.target c.m (by
    obtain ⟨M,hm,_,hb,hc⟩ := c.cert
    intro w hw
    obtain ⟨v,hv,e⟩ := shortMode M (Closed.deriv (asAff q).lin hc) _ hb w hw
    exact ⟨v,by omega,e⟩)
  entry q c i := answer abc full (q.rowFn (root (bit i))) (c.m+1) (by
    obtain ⟨M,hm,hz,_,hc⟩ := c.cert
    intro w hw
    cases w with
    | nil => exact ⟨[],by simp,hw⟩
    | cons a w =>
      obtain ⟨r,hr,e⟩ := hc _ hz (root (bit i)) a
      have ee : sub (root (bit i)) a (A := A) = zero := rfl
      rw [addz,ee,(asAff q).lin.zmap,zadd] at e
      have hu : sub (q.rowFn (root (bit i))) a ∈ M := e.symm ▸ hr
      obtain ⟨v,hv,he⟩ := shortMode M (Closed.deriv (asAff q).lin hc) _ hu w hw
      exact ⟨a::v,by simp;omega,he⟩)
  peel q a e c := ⟨_,peelSize q a e c.cert⟩
  sectionC q p hp c := ⟨_,sectionSize q p hp c.cert⟩
  pull _ _ c s := ⟨_,pullSize c.cert s.cert⟩
  guard d q a c t := ⟨_,guardSize d q a c.cert t.cert⟩
  reduce d p s a t c := ⟨_,(projSize p).after (t.cert.after c.cert)⟩

/-- Tiny end-to-end tests. X₀ = a X₀ + ε, X₁ = a X₁ + ε in the
    first case. In the second case X₁ has a different initial value. -/
def loopSys (same : Bool) : Sys Unit (Fin 2) where
  initial i := i == 0 || same
  step _ := Aff.linear id ⟨fun _ _ => rfl,fun _ h => h,fun _ _ _ => rfl⟩

def compareTest : Test Unit (Fin 2) where
  rowFn x w _ := x w 0 ^^ x w 1
  lin := {
    plus := by intro x y;funext w i;simp [add,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    empty := by intro x e;funext i;simp [e,z]
    branch := by intros;rfl }
  target := zero

def smoke (same : Bool) : Bool :=
  let b := finiteBackend [()] (by intro a;cases a;simp)
  let d := loopSys same
  let cd : ∀ a, Sized (d.step a) := fun _ => ⟨1,[zero],by simp,by simp,by simp [d,loopSys,Aff.linear],by
    intro r hr x a;simp at hr;subst r;exact ⟨zero,by simp,rfl⟩⟩
  let ct : Sized (asAff compareTest) := ⟨1,[zero],by simp,by simp,by simp [asAff,compareTest],by
    intro r hr x a;simp at hr;subst r;exact ⟨zero,by simp,rfl⟩⟩
  let dec := runTests b [()] (by intro a;cases a;simp) 2 d cd Unit [()]
    (by intro a;cases a;simp) (fun _ => compareTest) (fun _ => ct)
  match dec with
  | isTrue _ => true
  | isFalse _ => false

#eval smoke true
#eval smoke false
#guard smoke true
#guard !(smoke false)
end Spine.Lift
#print axioms Spine.Lift.finiteBackend
