import P196.NeutralNineForwardSearch.Shadow01Data

/-! The exact 9-word Cartesian part 10 of original box 3. -/
namespace NeutralNineForwardSearch.Shadow01
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_part10 : boxRejected part10=true := by
  decide +kernel

#print axioms checked_part10
end NeutralNineForwardSearch.Shadow01
