import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [61370, 62092); no saved-edge completeness assumption. -/
theorem rows_61370_62092 : ValidRange rowCheck 61370 722 := by
  apply rangeCheck_sound rowCheck 61370 722
  decide +kernel

#print axioms rows_61370_62092
end UniformSixRelaxationProbe.StationaryTripleRankChecks
