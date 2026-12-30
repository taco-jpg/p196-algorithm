import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [38988, 39710); no saved-edge completeness assumption. -/
theorem rows_38988_39710 : ValidRange rowCheck 38988 722 := by
  apply rangeCheck_sound rowCheck 38988 722
  decide +kernel

#print axioms rows_38988_39710
end UniformSixRelaxationProbe.StationaryTripleRankChecks
