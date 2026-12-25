import P196.NeutralNineForwardSearch.HeldQ0.Offset0Data

namespace NeutralNineForwardSearch.HeldQ0.Offset0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Saved root-mass branch; 20 fresh words meet both residue conditions. -/
theorem checked_part15 : residueBoxRejected part15=true := by
  decide +kernel

#print axioms checked_part15
end NeutralNineForwardSearch.HeldQ0.Offset0
