import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 36-word Cartesian part 02 of original box 0. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part02 : boxRejected part02=true := by
  decide +kernel

#print axioms checked_part02
end NeutralNineForwardSearch.Shadow01
