import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [18050, 18772); no saved-edge completeness assumption. -/
theorem rows_18050_18772 : ValidRange rowCheck 18050 722 := by
  apply rangeCheck_sound rowCheck 18050 722
  decide +kernel

#print axioms rows_18050_18772
end UniformSixRelaxationProbe.StationaryTripleRankChecks
