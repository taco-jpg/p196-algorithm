import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [47652, 48374); no saved-edge completeness assumption. -/
theorem rows_47652_48374 : ValidRange rowCheck 47652 722 := by
  apply rangeCheck_sound rowCheck 47652 722
  decide +kernel

#print axioms rows_47652_48374
end UniformSixRelaxationProbe.StationaryTripleRankChecks
