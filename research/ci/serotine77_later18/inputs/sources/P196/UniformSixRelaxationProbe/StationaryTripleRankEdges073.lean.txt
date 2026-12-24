import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [52706, 53428); no saved-edge completeness assumption. -/
theorem rows_52706_53428 : ValidRange rowCheck 52706 722 := by
  apply rangeCheck_sound rowCheck 52706 722
  decide +kernel

#print axioms rows_52706_53428
end UniformSixRelaxationProbe.StationaryTripleRankChecks
