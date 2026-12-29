import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [25270, 25992); no saved-edge completeness assumption. -/
theorem rows_25270_25992 : ValidRange rowCheck 25270 722 := by
  apply rangeCheck_sound rowCheck 25270 722
  decide +kernel

#print axioms rows_25270_25992
end UniformSixRelaxationProbe.StationaryTripleRankChecks
