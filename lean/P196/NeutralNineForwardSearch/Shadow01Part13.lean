import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 35-word Cartesian part 13 of original box 6. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part13 : boxRejected part13=true := by
  decide +kernel

#print axioms checked_part13
end NeutralNineForwardSearch.Shadow01
