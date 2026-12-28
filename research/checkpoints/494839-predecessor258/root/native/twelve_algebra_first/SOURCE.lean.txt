import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra

namespace W20ScalarT240.Terminal9FourNineTwelve
open Terminal9FourNineSmall
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The additional fifth12 case shares the previously defined four actual-cut gate. -/
theorem twelve_certificate : ∀ a b c d e f g : Fin 2,
    SmallGate (12 : Fin 19) a b c d e f g := by decide

#print axioms twelve_certificate
end W20ScalarT240.Terminal9FourNineTwelve
