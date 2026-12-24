import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 11-word Cartesian part 09 of original box 2. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part09 : boxRejected part09=true := by
  decide +kernel

#print axioms checked_part09
end NeutralNineForwardSearch.Shadow01
