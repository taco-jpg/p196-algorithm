import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53FiveNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (a : Fin 2) : List Nat := (step 53 [12,10,5] a.val).take 3
def row55 (a b : Fin 2) : List Nat := (step 54 (row54 a) b.val).take 3
def row56 (a b c : Fin 2) : List Nat := (step 55 (row55 a b) c.val).take 3
def row57 (a b c d : Fin 2) : List Nat := (step 56 (row56 a b c) d.val).take 2

private def Gate (a b c d : Fin 2) : Prop :=
  c.val=a.val → row57 a b c d=[8,9] →
  a.val=0 ∧ c.val=0 ∧ row54 a=[5,1,11] ∧
    row55 a b=[7,6,3] ∧ row56 a b c=[14,12,6]

private instance (a b c d : Fin 2) : Decidable (Gate a b c d) := by
  unfold Gate
  infer_instance

private theorem finite_gate : forall a b c d : Fin 2, Gate a b c d := by
  decide +kernel

theorem certificate (a b c d : Fin 2) (joined : c.val=a.val)
    (pair : row57 a b c d=[8,9]) :
    a.val=0 ∧ c.val=0 ∧ row54 a=[5,1,11] ∧
      row55 a b=[7,6,3] ∧ row56 a b c=[14,12,6] :=
  finite_gate a b c d joined pair

#print axioms certificate
end W20ScalarT240.Terminal53FiveNine
