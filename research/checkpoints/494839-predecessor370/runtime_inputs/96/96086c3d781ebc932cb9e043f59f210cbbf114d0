import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53FourClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 : List Nat := (step 53 [12,10,4] 1).take 3
def row55 (b : Fin 2) : List Nat := (step 54 row54 b.val).take 3
def row56 (b : Fin 2) : List Nat := (step 55 (row55 b) 0).take 3
def row57 (b d : Fin 2) : List Nat := (step 56 (row56 b) d.val).take 2

/-- The two unfixed actual inward bits remain independent. -/
theorem certificate : forall b d : Fin 2,
    row54=[5,1,10] ∧ row55 b=[7,6,2] ∧
    row56 b=[14,12,4] ∧ row57 b d=[8,7] := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal53FourClosed
