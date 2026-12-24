import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [59204, 59926); no saved-edge completeness assumption. -/
theorem rows_59204_59926 : ValidRange rowCheck 59204 722 := by
  apply rangeCheck_sound rowCheck 59204 722
  decide +kernel

#print axioms rows_59204_59926
end UniformSixRelaxationProbe.StationaryTripleRankChecks
