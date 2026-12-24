import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [60648, 61370); no saved-edge completeness assumption. -/
theorem rows_60648_61370 : ValidRange rowCheck 60648 722 := by
  apply rangeCheck_sound rowCheck 60648 722
  decide +kernel

#print axioms rows_60648_61370
end UniformSixRelaxationProbe.StationaryTripleRankChecks
