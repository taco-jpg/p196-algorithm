import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [4332, 5054); no saved-edge completeness assumption. -/
theorem rows_4332_5054 : ValidRange rowCheck 4332 722 := by
  apply rangeCheck_sound rowCheck 4332 722
  decide +kernel

#print axioms rows_4332_5054
end UniformSixRelaxationProbe.StationaryTripleRankChecks
