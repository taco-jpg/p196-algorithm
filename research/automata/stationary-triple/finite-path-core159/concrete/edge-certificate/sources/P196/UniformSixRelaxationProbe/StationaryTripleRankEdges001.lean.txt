import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [722, 1444); no saved-edge completeness assumption. -/
theorem rows_722_1444 : ValidRange rowCheck 722 722 := by
  apply rangeCheck_sound rowCheck 722 722
  decide +kernel

#print axioms rows_722_1444
end UniformSixRelaxationProbe.StationaryTripleRankChecks
