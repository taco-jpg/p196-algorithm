import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 55-word Cartesian part 07 of original box 2. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part07 : boxRejected part07=true := by
  decide +kernel

#print axioms checked_part07
end NeutralNineForwardSearch.Shadow01
