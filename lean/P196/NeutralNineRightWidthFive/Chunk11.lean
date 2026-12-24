import P196.NeutralNineRightWidthFive.Data

namespace NeutralNineRightWidthFive
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem chunk11_rejected :
    (chunk 11).all (fun P => !(follows 5 12 0 P))=true := by
  decide +kernel

#print axioms chunk11_rejected
end NeutralNineRightWidthFive
