import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [28880, 29602); no saved-edge completeness assumption. -/
theorem rows_28880_29602 : ValidRange rowCheck 28880 722 := by
  apply rangeCheck_sound rowCheck 28880 722
  decide +kernel

#print axioms rows_28880_29602
end UniformSixRelaxationProbe.StationaryTripleRankChecks
