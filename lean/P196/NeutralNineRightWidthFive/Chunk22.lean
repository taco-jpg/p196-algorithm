import P196.NeutralNineRightWidthFive.Data

namespace NeutralNineRightWidthFive
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem chunk22_rejected :
    (chunk 22).all (fun P => !(follows 5 12 0 P))=true := by
  decide +kernel

#print axioms chunk22_rejected
end NeutralNineRightWidthFive
