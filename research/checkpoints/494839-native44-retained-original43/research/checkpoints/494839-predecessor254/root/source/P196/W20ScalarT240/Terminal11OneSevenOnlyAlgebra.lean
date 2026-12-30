import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal11OneSevenOnly
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem predecessor_pair_gate : ∀ n : Fin 19, ∀ c : Fin 2,
    (step 10 [11,n.val] c.val).take 2=[1,2] → n.val=0 ∨ n.val=9 := by decide

#print axioms predecessor_pair_gate
end W20ScalarT240.Terminal11OneSevenOnly
