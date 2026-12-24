import P196.NeutralNineForwardSearch.WordV10Box0Data

/-! One exact 45-word part of the unchanged 225-word box. -/
namespace NeutralNineForwardSearch.WordV10Box0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part01 : boxRejected part01=true := by
  decide +kernel

#print axioms checked_part01
end NeutralNineForwardSearch.WordV10Box0
