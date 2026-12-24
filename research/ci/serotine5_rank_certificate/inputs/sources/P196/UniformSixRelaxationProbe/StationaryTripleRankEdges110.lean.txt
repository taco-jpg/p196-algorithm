import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [79420, 80142); no saved-edge completeness assumption. -/
theorem rows_79420_80142 : ValidRange rowCheck 79420 722 := by
  apply rangeCheck_sound rowCheck 79420 722
  decide +kernel

#print axioms rows_79420_80142
end UniformSixRelaxationProbe.StationaryTripleRankChecks
