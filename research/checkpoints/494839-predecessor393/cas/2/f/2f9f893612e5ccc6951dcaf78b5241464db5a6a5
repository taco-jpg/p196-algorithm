import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal41FourThird
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row41 (i : Fin 3) : List Nat := [2,4,4+i.val]
def row42 (i : Fin 3) (a : Fin 2) : List Nat :=
  (step 41 (row41 i) a.val).take 3
def row43 (i : Fin 3) (a b : Fin 2) : List Nat :=
  (step 42 (row42 i a) b.val).take 3
def row44 (i : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 43 (row43 i a b) c.val).take 3
def row45 (i : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 44 (row44 i a b c) d.val).take 2

/-- The new third-column implication uses the actual phase43 quotient and
the established phase45 second-coefficient domain. The two even-phase
inlets remain separate, including after the moving phase44 crop. -/
theorem certificate : ∀ i : Fin 3, ∀ a b c d : Fin 2,
    ((row43 i a b).getD 2 0+c.val)/10=1 →
    (row45 i a b c d).getD 1 0∈[5,7] →
    i.val=1 ∧ a.val=1 ∧ c.val=0 ∧
    row42 i a=[4,8,11] ∧ row43 i a b=[11,12,10] ∧
    row44 i a b c=[3,6,1] ∧ row45 i a b c d=[9,7] := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal41FourThird
