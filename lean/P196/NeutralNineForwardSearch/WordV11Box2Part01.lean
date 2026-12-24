import P196.NeutralNineForwardSearch.WordV11Box2Data

/-! One exact 24-word part of the saved 144-word box. -/
namespace NeutralNineForwardSearch.WordV11Box2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part01 : boxRejected part01=true := by
  decide +kernel

#print axioms checked_part01
end NeutralNineForwardSearch.WordV11Box2
