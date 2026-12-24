import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [62092, 62814); no saved-edge completeness assumption. -/
theorem rows_62092_62814 : ValidRange rowCheck 62092 722 := by
  apply rangeCheck_sound rowCheck 62092 722
  decide +kernel

#print axioms rows_62092_62814
end UniformSixRelaxationProbe.StationaryTripleRankChecks
