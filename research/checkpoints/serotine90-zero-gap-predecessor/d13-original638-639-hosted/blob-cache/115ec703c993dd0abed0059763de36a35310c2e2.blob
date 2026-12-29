import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [9386, 10108); no saved-edge completeness assumption. -/
theorem rows_9386_10108 : ValidRange rowCheck 9386 722 := by
  apply rangeCheck_sound rowCheck 9386 722
  decide +kernel

#print axioms rows_9386_10108
end UniformSixRelaxationProbe.StationaryTripleRankChecks
