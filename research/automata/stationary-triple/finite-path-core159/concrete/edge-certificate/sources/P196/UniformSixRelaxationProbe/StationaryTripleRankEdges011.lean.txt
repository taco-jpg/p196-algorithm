import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [7942, 8664); no saved-edge completeness assumption. -/
theorem rows_7942_8664 : ValidRange rowCheck 7942 722 := by
  apply rangeCheck_sound rowCheck 7942 722
  decide +kernel

#print axioms rows_7942_8664
end UniformSixRelaxationProbe.StationaryTripleRankChecks
