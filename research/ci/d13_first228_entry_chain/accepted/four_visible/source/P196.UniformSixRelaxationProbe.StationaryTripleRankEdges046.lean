import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [33212, 33934); no saved-edge completeness assumption. -/
theorem rows_33212_33934 : ValidRange rowCheck 33212 722 := by
  apply rangeCheck_sound rowCheck 33212 722
  decide +kernel

#print axioms rows_33212_33934
end UniformSixRelaxationProbe.StationaryTripleRankChecks
