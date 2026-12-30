import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [65702, 66424); no saved-edge completeness assumption. -/
theorem rows_65702_66424 : ValidRange rowCheck 65702 722 := by
  apply rangeCheck_sound rowCheck 65702 722
  decide +kernel

#print axioms rows_65702_66424
end UniformSixRelaxationProbe.StationaryTripleRankChecks
