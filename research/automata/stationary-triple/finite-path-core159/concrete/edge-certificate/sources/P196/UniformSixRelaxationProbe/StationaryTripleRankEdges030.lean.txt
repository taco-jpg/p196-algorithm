import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [21660, 22382); no saved-edge completeness assumption. -/
theorem rows_21660_22382 : ValidRange rowCheck 21660 722 := by
  apply rangeCheck_sound rowCheck 21660 722
  decide +kernel

#print axioms rows_21660_22382
end UniformSixRelaxationProbe.StationaryTripleRankChecks
