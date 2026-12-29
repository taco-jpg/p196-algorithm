import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal10ZeroPair
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem zero_pair_step : ∀ u : Fin 19, ∀ c : Fin 2,
    step 10 [11,0,u.val] c.val=[1,2,u.val%10+(u.val+c.val)/10] := by decide

theorem zero_pair_gate : ∀ u : Fin 19, ∀ c : Fin 2,
    10≤u.val%10+(u.val+c.val)/10 → u.val=9 ∧ c.val=1 := by decide

#print axioms zero_pair_step
#print axioms zero_pair_gate
end W20ScalarT240.Terminal10ZeroPair
