import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69OneZeroZeroClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem four_rows (a b c d : Fin 2) :
    (step 69 [12,10,1,0,0] a.val).take 5=[5,1,3,0,a.val] ∧
    (step 70 [5,1,3,0,a.val] b.val).take 5=[13,6,4,3,a.val] ∧
    (step 71 [13,6,4,3,a.val] c.val).take 5=[7,13,8,6,2*a.val+c.val] ∧
    (step 72 [7,13,8,6,2*a.val+c.val] d.val).take 4=
      [11,12,14,6+2*a.val+c.val] := by
  revert a b c d
  decide +kernel

theorem interval (a c : Fin 2) :
    5≤6+2*a.val+c.val ∧ 6+2*a.val+c.val≤14 := by
  have ha := a.isLt
  have hc := c.isLt
  omega

#print axioms four_rows
#print axioms interval
end W20ScalarT240.Terminal69OneZeroZeroClosed
