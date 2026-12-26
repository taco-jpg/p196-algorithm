import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [68590, 69312); no saved-edge completeness assumption. -/
theorem rows_68590_69312 : ValidRange rowCheck 68590 722 := by
  apply rangeCheck_sound rowCheck 68590 722
  decide +kernel

#print axioms rows_68590_69312
end UniformSixRelaxationProbe.StationaryTripleRankChecks
