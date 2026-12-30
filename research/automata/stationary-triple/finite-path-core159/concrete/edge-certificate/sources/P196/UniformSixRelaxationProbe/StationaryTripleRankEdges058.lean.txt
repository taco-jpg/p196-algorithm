import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [41876, 42598); no saved-edge completeness assumption. -/
theorem rows_41876_42598 : ValidRange rowCheck 41876 722 := by
  apply rangeCheck_sound rowCheck 41876 722
  decide +kernel

#print axioms rows_41876_42598
end UniformSixRelaxationProbe.StationaryTripleRankChecks
