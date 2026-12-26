import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [27436, 28158); no saved-edge completeness assumption. -/
theorem rows_27436_28158 : ValidRange rowCheck 27436 722 := by
  apply rangeCheck_sound rowCheck 27436 722
  decide +kernel

#print axioms rows_27436_28158
end UniformSixRelaxationProbe.StationaryTripleRankChecks
