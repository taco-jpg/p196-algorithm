import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [45486, 46208); no saved-edge completeness assumption. -/
theorem rows_45486_46208 : ValidRange rowCheck 45486 722 := by
  apply rangeCheck_sound rowCheck 45486 722
  decide +kernel

#print axioms rows_45486_46208
end UniformSixRelaxationProbe.StationaryTripleRankChecks
