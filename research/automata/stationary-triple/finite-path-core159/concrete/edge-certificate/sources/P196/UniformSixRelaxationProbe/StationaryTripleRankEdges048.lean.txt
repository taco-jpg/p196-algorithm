import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [34656, 35378); no saved-edge completeness assumption. -/
theorem rows_34656_35378 : ValidRange rowCheck 34656 722 := by
  apply rangeCheck_sound rowCheck 34656 722
  decide +kernel

#print axioms rows_34656_35378
end UniformSixRelaxationProbe.StationaryTripleRankChecks
