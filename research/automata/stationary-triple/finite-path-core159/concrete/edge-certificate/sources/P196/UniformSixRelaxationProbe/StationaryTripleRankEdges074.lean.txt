import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [53428, 54150); no saved-edge completeness assumption. -/
theorem rows_53428_54150 : ValidRange rowCheck 53428 722 := by
  apply rangeCheck_sound rowCheck 53428 722
  decide +kernel

#print axioms rows_53428_54150
end UniformSixRelaxationProbe.StationaryTripleRankChecks
