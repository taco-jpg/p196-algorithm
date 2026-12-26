import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [70756, 71478); no saved-edge completeness assumption. -/
theorem rows_70756_71478 : ValidRange rowCheck 70756 722 := by
  apply rangeCheck_sound rowCheck 70756 722
  decide +kernel

#print axioms rows_70756_71478
end UniformSixRelaxationProbe.StationaryTripleRankChecks
