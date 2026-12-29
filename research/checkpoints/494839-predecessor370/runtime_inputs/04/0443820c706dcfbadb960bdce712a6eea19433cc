import P196.W20ScalarT240.Terminal65ThirdAlgebra

namespace W20ScalarT240.Terminal65ThirteenFourFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,13,4,w.val] a.val).take 4
def row67 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 w a) b.val).take 4

/-- A structural projection of the accepted65 third profile. -/
theorem selected_four_ports (a b c v : Nat)
    (h : Terminal65Third.Selection 13 4 a b c v) : a=0 ∧ b=0 ∧ c=0 := by
  have ports : a=0 ∧ b=0 ∧ c=0 ∧ v=10 := by
    simpa [Terminal65Third.Selection] using h
  exact ⟨ports.1,ports.2.1,ports.2.2.1⟩

private def Gate (w : Fin 19) (a b c : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row66 w a).getD 3 0+b.val)/10=0 →
  ((row67 w a b).getD 3 0+c.val)/10=0 →
  w.val=0 ∧ a.val=0 ∧ c.val=0 ∧
  row66 w a=[11,6,9,0] ∧ row67 w a b=[11,8,15,9]

private noncomputable instance (w : Fin 19) (a b c : Fin 2) :
    Decidable (Gate w a b c) := by
  unfold Gate
  infer_instance

/-- This new fourth-column implication has19*2^3 bounded inputs.
The middle cut4 inlet b is independent and is not fixed by the result. -/
private theorem checked : ∀ w : Fin 19, ∀ a b c : Fin 2, Gate w a b c := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c : Fin 2)
    (first : (w.val+a.val)/10=0)
    (middle : ((row66 w a).getD 3 0+b.val)/10=0)
    (last : ((row67 w a b).getD 3 0+c.val)/10=0) :
    w.val=0 ∧ a.val=0 ∧ c.val=0 ∧
    row66 w a=[11,6,9,0] ∧ row67 w a b=[11,8,15,9] :=
  checked w a b c first middle last

#print axioms selected_four_ports
#print axioms certificate
end W20ScalarT240.Terminal65ThirteenFourFourth
