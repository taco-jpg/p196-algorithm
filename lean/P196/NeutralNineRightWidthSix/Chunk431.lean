import P196.NeutralNineRightWidthSix.Data
import P196.NeutralNineRightFiniteSearch.Closed

namespace NeutralNineRightWidthSix
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem chunk431_rejected :
    (chunk 431).all (fun P => !(closedCheck 6 P))=true := by
  decide +kernel

#print axioms chunk431_rejected
end NeutralNineRightWidthSix
