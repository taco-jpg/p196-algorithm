import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra

namespace W20ScalarT240.Terminal9FourNineThirteen
open Terminal9FourNineSmall
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem thirteen_certificate : ∀ a b c d e f g : Fin 2,
    SmallGate (13 : Fin 19) a b c d e f g := by decide

#print axioms thirteen_certificate
end W20ScalarT240.Terminal9FourNineThirteen
