import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [57760, 58482); no saved-edge completeness assumption. -/
theorem rows_57760_58482 : ValidRange rowCheck 57760 722 := by
  apply rangeCheck_sound rowCheck 57760 722
  decide +kernel

#print axioms rows_57760_58482
end UniformSixRelaxationProbe.StationaryTripleRankChecks
