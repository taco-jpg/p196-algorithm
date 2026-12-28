import P196.W20ScalarT240.Terminal9FourTenProfileDefinitions

namespace W20ScalarT240.Terminal9FourTenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem at_17 : ∀ a b c d e f g h i : Fin 2, TenGate 17 a b c d e f g h i := by
  decide +kernel

#print axioms at_17
end W20ScalarT240.Terminal9FourTenProfile
