import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 18-word Cartesian part 17 of original box 7. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part17 : boxRejected part17=true := by
  decide +kernel

#print axioms checked_part17
end NeutralNineForwardSearch.Shadow01
