import P196.NeutralNineForwardSearch.HeldQ0.Offset2Data

namespace NeutralNineForwardSearch.HeldQ0.Offset2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Saved root-mass branch; 18 fresh words meet both residue conditions. -/
theorem checked_part13 : residueBoxRejected part13=true := by
  decide +kernel

#print axioms checked_part13
end NeutralNineForwardSearch.HeldQ0.Offset2
