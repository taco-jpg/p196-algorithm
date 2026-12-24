import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [72200, 72922); no saved-edge completeness assumption. -/
theorem rows_72200_72922 : ValidRange rowCheck 72200 722 := by
  apply rangeCheck_sound rowCheck 72200 722
  decide +kernel

#print axioms rows_72200_72922
end UniformSixRelaxationProbe.StationaryTripleRankChecks
