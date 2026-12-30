import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [12996, 13718); no saved-edge completeness assumption. -/
theorem rows_12996_13718 : ValidRange rowCheck 12996 722 := by
  apply rangeCheck_sound rowCheck 12996 722
  decide +kernel

#print axioms rows_12996_13718
end UniformSixRelaxationProbe.StationaryTripleRankChecks
