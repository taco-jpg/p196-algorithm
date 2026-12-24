import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 63-word Cartesian part 16 of original box 7. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part16 : boxRejected part16=true := by
  decide +kernel

#print axioms checked_part16
end NeutralNineForwardSearch.Shadow01
