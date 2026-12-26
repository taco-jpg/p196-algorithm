import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [10830, 11552); no saved-edge completeness assumption. -/
theorem rows_10830_11552 : ValidRange rowCheck 10830 722 := by
  apply rangeCheck_sound rowCheck 10830 722
  decide +kernel

#print axioms rows_10830_11552
end UniformSixRelaxationProbe.StationaryTripleRankChecks
