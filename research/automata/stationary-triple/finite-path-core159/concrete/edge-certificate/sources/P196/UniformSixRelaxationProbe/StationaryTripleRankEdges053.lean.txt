import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [38266, 38988); no saved-edge completeness assumption. -/
theorem rows_38266_38988 : ValidRange rowCheck 38266 722 := by
  apply rangeCheck_sound rowCheck 38266 722
  decide +kernel

#print axioms rows_38266_38988
end UniformSixRelaxationProbe.StationaryTripleRankChecks
