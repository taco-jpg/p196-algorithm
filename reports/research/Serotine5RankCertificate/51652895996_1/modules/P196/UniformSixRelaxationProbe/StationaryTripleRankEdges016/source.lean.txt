import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [11552, 12274); no saved-edge completeness assumption. -/
theorem rows_11552_12274 : ValidRange rowCheck 11552 722 := by
  apply rangeCheck_sound rowCheck 11552 722
  decide +kernel

#print axioms rows_11552_12274
end UniformSixRelaxationProbe.StationaryTripleRankChecks
