import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [67868, 68590); no saved-edge completeness assumption. -/
theorem rows_67868_68590 : ValidRange rowCheck 67868 722 := by
  apply rangeCheck_sound rowCheck 67868 722
  decide +kernel

#print axioms rows_67868_68590
end UniformSixRelaxationProbe.StationaryTripleRankChecks
