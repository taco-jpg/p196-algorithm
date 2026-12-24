import P196.NeutralNineRightWidthSix.Data
import P196.NeutralNineRightFiniteSearch.Closed

namespace NeutralNineRightWidthSix
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem chunk337_rejected :
    (chunk 337).all (fun P => !(closedCheck 6 P))=true := by
  decide +kernel

#print axioms chunk337_rejected
end NeutralNineRightWidthSix
