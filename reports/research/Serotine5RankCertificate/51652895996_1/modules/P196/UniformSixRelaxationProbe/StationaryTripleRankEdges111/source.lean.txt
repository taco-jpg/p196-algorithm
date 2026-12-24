import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [80142, 80864); no saved-edge completeness assumption. -/
theorem rows_80142_80864 : ValidRange rowCheck 80142 722 := by
  apply rangeCheck_sound rowCheck 80142 722
  decide +kernel

#print axioms rows_80142_80864
end UniformSixRelaxationProbe.StationaryTripleRankChecks
