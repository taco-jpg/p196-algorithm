import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [69312, 70034); no saved-edge completeness assumption. -/
theorem rows_69312_70034 : ValidRange rowCheck 69312 722 := by
  apply rangeCheck_sound rowCheck 69312 722
  decide +kernel

#print axioms rows_69312_70034
end UniformSixRelaxationProbe.StationaryTripleRankChecks
