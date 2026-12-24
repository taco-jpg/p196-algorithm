import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 36-word Cartesian part 06 of original box 1. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part06 : boxRejected part06=true := by
  decide +kernel

#print axioms checked_part06
end NeutralNineForwardSearch.Shadow01
