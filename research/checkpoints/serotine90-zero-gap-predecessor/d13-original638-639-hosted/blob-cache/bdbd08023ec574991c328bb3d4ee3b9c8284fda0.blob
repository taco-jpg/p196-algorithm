import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [23104, 23826); no saved-edge completeness assumption. -/
theorem rows_23104_23826 : ValidRange rowCheck 23104 722 := by
  apply rangeCheck_sound rowCheck 23104 722
  decide +kernel

#print axioms rows_23104_23826
end UniformSixRelaxationProbe.StationaryTripleRankChecks
