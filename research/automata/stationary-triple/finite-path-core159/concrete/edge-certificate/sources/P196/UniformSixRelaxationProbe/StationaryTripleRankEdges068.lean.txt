import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [49096, 49818); no saved-edge completeness assumption. -/
theorem rows_49096_49818 : ValidRange rowCheck 49096 722 := by
  apply rangeCheck_sound rowCheck 49096 722
  decide +kernel

#print axioms rows_49096_49818
end UniformSixRelaxationProbe.StationaryTripleRankChecks
