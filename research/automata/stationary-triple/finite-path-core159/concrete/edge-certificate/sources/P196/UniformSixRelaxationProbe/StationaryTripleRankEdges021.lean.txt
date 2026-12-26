import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [15162, 15884); no saved-edge completeness assumption. -/
theorem rows_15162_15884 : ValidRange rowCheck 15162 722 := by
  apply rangeCheck_sound rowCheck 15162 722
  decide +kernel

#print axioms rows_15162_15884
end UniformSixRelaxationProbe.StationaryTripleRankChecks
