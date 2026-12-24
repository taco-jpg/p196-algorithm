import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [64980, 65702); no saved-edge completeness assumption. -/
theorem rows_64980_65702 : ValidRange rowCheck 64980 722 := by
  apply rangeCheck_sound rowCheck 64980 722
  decide +kernel

#print axioms rows_64980_65702
end UniformSixRelaxationProbe.StationaryTripleRankChecks
