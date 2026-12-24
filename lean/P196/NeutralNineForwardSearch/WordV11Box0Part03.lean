import P196.NeutralNineForwardSearch.WordV11Box0Data

/-! One exact 24-word part of the saved 144-word box. -/
namespace NeutralNineForwardSearch.WordV11Box0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part03 : boxRejected part03=true := by
  decide +kernel

#print axioms checked_part03
end NeutralNineForwardSearch.WordV11Box0
