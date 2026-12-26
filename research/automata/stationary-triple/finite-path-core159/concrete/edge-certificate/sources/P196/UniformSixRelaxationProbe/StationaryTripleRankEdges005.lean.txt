import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [3610, 4332); no saved-edge completeness assumption. -/
theorem rows_3610_4332 : ValidRange rowCheck 3610 722 := by
  apply rangeCheck_sound rowCheck 3610 722
  decide +kernel

#print axioms rows_3610_4332
end UniformSixRelaxationProbe.StationaryTripleRankChecks
