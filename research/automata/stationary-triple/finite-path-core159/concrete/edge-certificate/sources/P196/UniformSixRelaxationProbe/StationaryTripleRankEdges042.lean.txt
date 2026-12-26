import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [30324, 31046); no saved-edge completeness assumption. -/
theorem rows_30324_31046 : ValidRange rowCheck 30324 722 := by
  apply rangeCheck_sound rowCheck 30324 722
  decide +kernel

#print axioms rows_30324_31046
end UniformSixRelaxationProbe.StationaryTripleRankChecks
