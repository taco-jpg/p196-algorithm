import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [71478, 72200); no saved-edge completeness assumption. -/
theorem rows_71478_72200 : ValidRange rowCheck 71478 722 := by
  apply rangeCheck_sound rowCheck 71478 722
  decide +kernel

#print axioms rows_71478_72200
end UniformSixRelaxationProbe.StationaryTripleRankChecks
