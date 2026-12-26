import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [59926, 60648); no saved-edge completeness assumption. -/
theorem rows_59926_60648 : ValidRange rowCheck 59926 722 := by
  apply rangeCheck_sound rowCheck 59926 722
  decide +kernel

#print axioms rows_59926_60648
end UniformSixRelaxationProbe.StationaryTripleRankChecks
