import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [48374, 49096); no saved-edge completeness assumption. -/
theorem rows_48374_49096 : ValidRange rowCheck 48374 722 := by
  apply rangeCheck_sound rowCheck 48374 722
  decide +kernel

#print axioms rows_48374_49096
end UniformSixRelaxationProbe.StationaryTripleRankChecks
