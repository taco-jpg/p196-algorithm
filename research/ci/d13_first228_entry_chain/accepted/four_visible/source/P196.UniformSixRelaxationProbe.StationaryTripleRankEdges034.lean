import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [24548, 25270); no saved-edge completeness assumption. -/
theorem rows_24548_25270 : ValidRange rowCheck 24548 722 := by
  apply rangeCheck_sound rowCheck 24548 722
  decide +kernel

#print axioms rows_24548_25270
end UniformSixRelaxationProbe.StationaryTripleRankChecks
