import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [43320, 44042); no saved-edge completeness assumption. -/
theorem rows_43320_44042 : ValidRange rowCheck 43320 722 := by
  apply rangeCheck_sound rowCheck 43320 722
  decide +kernel

#print axioms rows_43320_44042
end UniformSixRelaxationProbe.StationaryTripleRankChecks
