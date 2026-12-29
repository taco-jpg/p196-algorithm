import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65FifteenFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (z : Nat) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,15,z,w.val] a.val).take 4
def row67 (z : Nat) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 z w a) b.val).take 4
def row68 (z : Nat) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 z w a b) c.val).take 4
def row69 (z : Nat) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 z w a b c) d.val).take 3

/-- The cut66 restriction belongs only to the first source9 arm.
Every other omitted inlet remains a separate parameter. -/
def SourcePort (z w a b : Nat) : Prop :=
  (z=9 ∧ ((w=14 ∧ a=0 ∧ b=0) ∨ (w=18 ∧ a=1))) ∨
  (z=14 ∧ w=8 ∧ a=1)

private instance (z w a b : Nat) : Decidable (SourcePort z w a b) := by
  unfold SourcePort
  infer_instance

def Profile (z w a b c d : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  SourcePort z w a b ∧ c=1 ∧ d=1 ∧
  q66=[11,11,if z=9 then 0 else 9,9+9*a] ∧
  q67=[11,4,2,9] ∧ q68=[3,9,5,9] ∧ q69=[12,14,15]

private instance (z w a b c d : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (Profile z w a b c d q66 q67 q68 q69) := by
  unfold Profile
  infer_instance

private def Gate (z : Nat) (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=(if z=9 then 1 else 0) →
  (z=14 → ((row66 z w a).getD 3 0+b.val)/10=1) →
  ((row67 z w a b).getD 3 0+c.val)/10=1 →
  (row69 z w a b c d).getD 2 0∈[11,13,15,17] →
  Profile z w.val a.val b.val c.val d.val
    (row66 z w a) (row67 z w a b) (row68 z w a b c) (row69 z w a b c d)

private noncomputable instance (z : Nat) (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z w a b c d) := by
  unfold Gate
  infer_instance

private theorem checked_nine : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 9 w a b c d := by
  decide +kernel

private theorem checked_fourteen : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 14 w a b c d := by
  decide +kernel

/-- Two new304-cell implications attach a fourth column to the existing
source65 third profile and the SAME accepted69 third cover. -/
theorem certificate (z : Nat) (w : Fin 19) (a b c d : Fin 2)
    (hz : z=9 ∨ z=14)
    (first : (w.val+a.val)/10=(if z=9 then 1 else 0))
    (middle : z=14 → ((row66 z w a).getD 3 0+b.val)/10=1)
    (last : ((row67 z w a b).getD 3 0+c.val)/10=1)
    (future : (row69 z w a b c d).getD 2 0∈[11,13,15,17]) :
    Profile z w.val a.val b.val c.val d.val
      (row66 z w a) (row67 z w a b) (row68 z w a b c) (row69 z w a b c d) := by
  rcases hz with rfl | rfl
  · exact checked_nine w a b c d first middle last future
  · exact checked_fourteen w a b c d first middle last future

theorem source_ports (z w a b c d : Nat) (q66 q67 q68 q69 : List Nat)
    (h : Profile z w a b c d q66 q67 q68 q69) :
    SourcePort z w a b ∧ c=1 ∧ d=1 ∧
      q67=[11,4,2,9] ∧ q68=[3,9,5,9] ∧ q69=[12,14,15] := by
  rcases h with ⟨source,hc,hd,_,h67,h68,h69⟩
  exact ⟨source,hc,hd,h67,h68,h69⟩

theorem trap_low_port : ∀ l : Fin 2, (norm [3,9,5,9] l.val).2=0 := by
  decide +kernel

#print axioms certificate
#print axioms source_ports
#print axioms trap_low_port
end W20ScalarT240.Terminal65FifteenFourth
