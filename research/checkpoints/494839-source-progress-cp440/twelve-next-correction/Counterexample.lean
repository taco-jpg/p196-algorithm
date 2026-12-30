import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73TwelveNextLiteralCorrection
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem exact_four_image :
    step 73 [11,12,12,4] 0=[4,6,5,9] := by
  decide +kernel

theorem withdrawn_four_image_false :
    step 73 [11,12,12,4] 0≠[4,6,5,8] := by
  decide +kernel

#print axioms exact_four_image
#print axioms withdrawn_four_image_false
end W20ScalarT240.Terminal73TwelveNextLiteralCorrection
