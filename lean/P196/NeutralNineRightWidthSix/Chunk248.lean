import P196.NeutralNineRightWidthSix.Data
import P196.NeutralNineRightFiniteSearch.Closed

namespace NeutralNineRightWidthSix
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem chunk248_rejected :
    (chunk 248).all (fun P => !(closedCheck 6 P))=true := by
  decide +kernel

#print axioms chunk248_rejected
end NeutralNineRightWidthSix
