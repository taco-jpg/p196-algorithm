import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [2888, 3610); no saved-edge completeness assumption. -/
theorem rows_2888_3610 : ValidRange rowCheck 2888 722 := by
  apply rangeCheck_sound rowCheck 2888 722
  decide +kernel

#print axioms rows_2888_3610
end UniformSixRelaxationProbe.StationaryTripleRankChecks
