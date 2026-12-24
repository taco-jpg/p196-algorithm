import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [29602, 30324); no saved-edge completeness assumption. -/
theorem rows_29602_30324 : ValidRange rowCheck 29602 722 := by
  apply rangeCheck_sound rowCheck 29602 722
  decide +kernel

#print axioms rows_29602_30324
end UniformSixRelaxationProbe.StationaryTripleRankChecks
