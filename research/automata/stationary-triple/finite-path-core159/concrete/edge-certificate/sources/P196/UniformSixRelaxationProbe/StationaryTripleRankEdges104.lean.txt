import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [75088, 75810); no saved-edge completeness assumption. -/
theorem rows_75088_75810 : ValidRange rowCheck 75088 722 := by
  apply rangeCheck_sound rowCheck 75088 722
  decide +kernel

#print axioms rows_75088_75810
end UniformSixRelaxationProbe.StationaryTripleRankChecks
