import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [42598, 43320); no saved-edge completeness assumption. -/
theorem rows_42598_43320 : ValidRange rowCheck 42598 722 := by
  apply rangeCheck_sound rowCheck 42598 722
  decide +kernel

#print axioms rows_42598_43320
end UniformSixRelaxationProbe.StationaryTripleRankChecks
