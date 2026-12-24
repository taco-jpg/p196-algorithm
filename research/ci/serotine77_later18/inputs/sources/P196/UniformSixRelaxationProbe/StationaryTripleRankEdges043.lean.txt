import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [31046, 31768); no saved-edge completeness assumption. -/
theorem rows_31046_31768 : ValidRange rowCheck 31046 722 := by
  apply rangeCheck_sound rowCheck 31046 722
  decide +kernel

#print axioms rows_31046_31768
end UniformSixRelaxationProbe.StationaryTripleRankChecks
