import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [51984, 52706); no saved-edge completeness assumption. -/
theorem rows_51984_52706 : ValidRange rowCheck 51984 722 := by
  apply rangeCheck_sound rowCheck 51984 722
  decide +kernel

#print axioms rows_51984_52706
end UniformSixRelaxationProbe.StationaryTripleRankChecks
