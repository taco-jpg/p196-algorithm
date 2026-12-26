import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [14440, 15162); no saved-edge completeness assumption. -/
theorem rows_14440_15162 : ValidRange rowCheck 14440 722 := by
  apply rangeCheck_sound rowCheck 14440 722
  decide +kernel

#print axioms rows_14440_15162
end UniformSixRelaxationProbe.StationaryTripleRankChecks
