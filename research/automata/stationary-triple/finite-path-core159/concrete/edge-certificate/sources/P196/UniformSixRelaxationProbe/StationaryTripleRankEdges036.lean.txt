import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [25992, 26714); no saved-edge completeness assumption. -/
theorem rows_25992_26714 : ValidRange rowCheck 25992 722 := by
  apply rangeCheck_sound rowCheck 25992 722
  decide +kernel

#print axioms rows_25992_26714
end UniformSixRelaxationProbe.StationaryTripleRankChecks
