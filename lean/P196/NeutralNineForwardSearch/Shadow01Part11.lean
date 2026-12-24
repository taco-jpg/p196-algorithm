import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 64-word Cartesian part 11 of original box 4. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part11 : boxRejected part11=true := by
  decide +kernel

#print axioms checked_part11
end NeutralNineForwardSearch.Shadow01
