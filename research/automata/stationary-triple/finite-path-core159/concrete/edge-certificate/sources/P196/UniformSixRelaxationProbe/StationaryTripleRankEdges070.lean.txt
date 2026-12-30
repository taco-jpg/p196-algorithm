import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [50540, 51262); no saved-edge completeness assumption. -/
theorem rows_50540_51262 : ValidRange rowCheck 50540 722 := by
  apply rangeCheck_sound rowCheck 50540 722
  decide +kernel

#print axioms rows_50540_51262
end UniformSixRelaxationProbe.StationaryTripleRankChecks
