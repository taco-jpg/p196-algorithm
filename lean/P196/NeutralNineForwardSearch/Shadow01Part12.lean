import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 16-word Cartesian part 12 of original box 5. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part12 : boxRejected part12=true := by
  decide +kernel

#print axioms checked_part12
end NeutralNineForwardSearch.Shadow01
