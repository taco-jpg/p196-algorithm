import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedAlgebra

namespace W20ScalarT240.Terminal69SixSeventhFuturePorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev F72 := Terminal69EightSeventhSeventeenFuture.eighth72
abbrev F74 := Terminal69EightSeventhSeventeenFuture.seventh74
abbrev F75 := Terminal69EightSeventhSeventeenFuture.seventh75
abbrev F76 := Terminal69EightSeventhSeventeenFuture.seventh76
abbrev F77 := Terminal69EightSeventhSeventeenFuture.sixth77
abbrev F73 := Terminal69SixSeventhColumnRefined.seventh73

def phase73 (v b c : Nat) : Nat := F73 (F72 v b) c
def phase74 (v b c d : Nat) : Nat := F74 (phase73 v b c) d
def phase75 (v b c d e : Nat) : Nat := F75 (phase74 v b c d) e

def LateGate (v b c d e f g j : Nat) : Prop :=
  (v+b)/10=1 ∧ (phase73 v b c+d)/10=1 ∧
    ((phase75 v b c d e+f)/10=1 →
      (F77 (F76 (phase75 v b c d e) f) g+j)/10=0)

def LatePort (v b c d w t u p : Nat) : Prop :=
  (v=9 ∧ b=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=18 ∧ u=17 ∧ p=14) ∨
  (v=10 ∧ b=1 ∧ d=1 ∧ w=1 ∧ t=9 ∧ u=0 ∧ p=6) ∨
  (v=11 ∧ b=0 ∧ d=0 ∧ w=2 ∧ t=10 ∧ u=1 ∧ p=7) ∨
  (v=11 ∧ b=0 ∧ d=1 ∧ w=2 ∧ t=10 ∧ u=2 ∧ p=8) ∨
  (v=11 ∧ b=1 ∧ d=0 ∧ w=3 ∧ t=11 ∧ u=3 ∧ p=9) ∨
  (v=11 ∧ b=1 ∧ d=1 ∧ w=3 ∧ t=11 ∧ u=4 ∧ p=10) ∨
  (v=12 ∧ b=1 ∧ d=1 ∧ w=5 ∧ t=13 ∧ u=8 ∧ p=14) ∨
  (v=13 ∧ b=0 ∧ d=1 ∧ w=6 ∧ t=14 ∧ u=10 ∧ p=7) ∨
  (v=13 ∧ b=1 ∧ d=0 ∧ w=7 ∧ t=15 ∧ u=11 ∧ p=8) ∨
  (v=13 ∧ b=1 ∧ d=1 ∧ w=7 ∧ t=15 ∧ u=12 ∧ p=9)

/-- A 640-input implication using the conditional late gate. -/
theorem late_certificate : ∀ (x : Fin 5) (b c d e f g j : Fin 2),
    LateGate (9+x.val) b.val c.val d.val e.val f.val g.val j.val →
    LatePort (9+x.val) b.val c.val d.val
      (F72 (9+x.val) b.val) (phase73 (9+x.val) b.val c.val)
      (phase74 (9+x.val) b.val c.val d.val)
      (phase75 (9+x.val) b.val c.val d.val e.val) := by
  unfold LateGate LatePort
  decide +kernel

theorem late_port (v : Nat) (b c d e f g j : Fin 2)
    (hv : 9≤v ∧ v≤13)
    (gate : LateGate v b.val c.val d.val e.val f.val g.val j.val) :
    LatePort v b.val c.val d.val (F72 v b.val)
      (phase73 v b.val c.val) (phase74 v b.val c.val d.val)
      (phase75 v b.val c.val d.val e.val) := by
  have recover : 9+(v-9)=v := by omega
  have cert := late_certificate ⟨v-9,by omega⟩ b c d e f g j
    (by simpa only [recover] using gate)
  simpa only [recover] using cert

theorem late_values (v b c d w t u p : Nat)
    (selected : LatePort v b c d w t u p) : p∈[6,7,8,9,10,14] := by
  unfold LatePort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem nine_port (v b c d w t u p : Nat) (nine : v=9)
    (selected : LatePort v b c d w t u p) :
    b=1 ∧ c=1 ∧ d=0 ∧ w=9 ∧ t=18 ∧ u=17 ∧ p=14 := by
  unfold LatePort at selected
  omega

theorem twelve_port (v b c d w t u p : Nat) (twelve : v=12)
    (selected : LatePort v b c d w t u p) :
    b=1 ∧ d=1 ∧ w=5 ∧ t=13 ∧ u=8 ∧ p=14 := by
  unfold LatePort at selected
  omega

def HighLateShape (p f g j z r : Nat) : Prop :=
  (p=10 ∧ f=0 ∧ z=0 ∧ r=9 ∧ j=0) ∨
  ((p=9 ∨ p=14) ∧ f=1 ∧ z=9 ∧
    ((g=0 ∧ r=8) ∨ (g=1 ∧ r=9 ∧ j=0)))

theorem high_shape_certificate : ∀ (p : Fin 19) (f g j : Fin 2),
    (p.val+f.val)/10=1 →
    (F77 (F76 p.val f.val) g.val+j.val)/10=0 →
    HighLateShape p.val f.val g.val j.val
      (F76 p.val f.val) (F77 (F76 p.val f.val) g.val) := by
  unfold HighLateShape
  decide +kernel

theorem high_late_shape (p : Nat) (f g j : Fin 2)
    (hp : p≤18) (cut : (p+f.val)/10=1)
    (gate : (F77 (F76 p f.val) g.val+j.val)/10=0) :
    HighLateShape p f.val g.val j.val
      (F76 p f.val) (F77 (F76 p f.val) g.val) := by
  exact high_shape_certificate ⟨p,by omega⟩ f g j cut gate

#print axioms late_certificate
#print axioms late_port
#print axioms late_values
#print axioms nine_port
#print axioms twelve_port
#print axioms high_shape_certificate
#print axioms high_late_shape
end W20ScalarT240.Terminal69SixSeventhFuturePorts
