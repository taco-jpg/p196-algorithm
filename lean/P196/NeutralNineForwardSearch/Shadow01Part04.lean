import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 36-word Cartesian part 04 of original box 0. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part04 : boxRejected part04=true := by
  decide +kernel

#print axioms checked_part04
end NeutralNineForwardSearch.Shadow01
