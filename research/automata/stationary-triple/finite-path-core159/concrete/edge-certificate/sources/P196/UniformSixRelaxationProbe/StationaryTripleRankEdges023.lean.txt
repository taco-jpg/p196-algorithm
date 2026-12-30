import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [16606, 17328); no saved-edge completeness assumption. -/
theorem rows_16606_17328 : ValidRange rowCheck 16606 722 := by
  apply rangeCheck_sound rowCheck 16606 722
  decide +kernel

#print axioms rows_16606_17328
end UniformSixRelaxationProbe.StationaryTripleRankChecks
