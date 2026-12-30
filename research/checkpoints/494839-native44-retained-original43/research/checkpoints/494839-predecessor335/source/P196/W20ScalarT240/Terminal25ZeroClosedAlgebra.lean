import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25ZeroClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (j a : Fin 2) : List Nat :=
  (step 33 [10,3,6,13,8+j.val] a.val).take 5
def row35 (j a b : Fin 2) : List Nat :=
  (step 34 (row34 j a) b.val).take 5

private theorem checked : ∀ j a b c : Fin 2,
    (8+j.val+a.val)/10=0 →
    ((row35 j a b).getD 4 0+c.val)/10=1 := by decide +kernel

theorem certificate (j a b c : Fin 2) (zero33 : (8+j.val+a.val)/10=0) :
    ((row35 j a b).getD 4 0+c.val)/10=1 := checked j a b c zero33

#print axioms certificate
end W20ScalarT240.Terminal25ZeroClosed
