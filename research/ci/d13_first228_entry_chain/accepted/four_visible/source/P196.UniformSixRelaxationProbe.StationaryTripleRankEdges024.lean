import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [17328, 18050); no saved-edge completeness assumption. -/
theorem rows_17328_18050 : ValidRange rowCheck 17328 722 := by
  apply rangeCheck_sound rowCheck 17328 722
  decide +kernel

#print axioms rows_17328_18050
end UniformSixRelaxationProbe.StationaryTripleRankChecks
