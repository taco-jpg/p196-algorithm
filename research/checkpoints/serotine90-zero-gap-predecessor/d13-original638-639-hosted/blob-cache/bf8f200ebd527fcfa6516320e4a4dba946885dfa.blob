import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [23826, 24548); no saved-edge completeness assumption. -/
theorem rows_23826_24548 : ValidRange rowCheck 23826 722 := by
  apply rangeCheck_sound rowCheck 23826 722
  decide +kernel

#print axioms rows_23826_24548
end UniformSixRelaxationProbe.StationaryTripleRankChecks
