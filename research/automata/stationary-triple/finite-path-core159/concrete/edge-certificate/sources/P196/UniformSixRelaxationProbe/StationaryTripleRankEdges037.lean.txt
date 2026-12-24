import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [26714, 27436); no saved-edge completeness assumption. -/
theorem rows_26714_27436 : ValidRange rowCheck 26714 722 := by
  apply rangeCheck_sound rowCheck 26714 722
  decide +kernel

#print axioms rows_26714_27436
end UniformSixRelaxationProbe.StationaryTripleRankChecks
