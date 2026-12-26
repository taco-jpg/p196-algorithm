import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [40432, 41154); no saved-edge completeness assumption. -/
theorem rows_40432_41154 : ValidRange rowCheck 40432 722 := by
  apply rangeCheck_sound rowCheck 40432 722
  decide +kernel

#print axioms rows_40432_41154
end UniformSixRelaxationProbe.StationaryTripleRankChecks
