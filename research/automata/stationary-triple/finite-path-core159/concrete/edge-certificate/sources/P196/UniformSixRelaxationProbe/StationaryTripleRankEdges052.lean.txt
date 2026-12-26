import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [37544, 38266); no saved-edge completeness assumption. -/
theorem rows_37544_38266 : ValidRange rowCheck 37544 722 := by
  apply rangeCheck_sound rowCheck 37544 722
  decide +kernel

#print axioms rows_37544_38266
end UniformSixRelaxationProbe.StationaryTripleRankChecks
