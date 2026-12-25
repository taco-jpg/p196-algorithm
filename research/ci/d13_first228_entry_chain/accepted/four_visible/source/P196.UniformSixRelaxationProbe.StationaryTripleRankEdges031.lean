import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [22382, 23104); no saved-edge completeness assumption. -/
theorem rows_22382_23104 : ValidRange rowCheck 22382 722 := by
  apply rangeCheck_sound rowCheck 22382 722
  decide +kernel

#print axioms rows_22382_23104
end UniformSixRelaxationProbe.StationaryTripleRankChecks
