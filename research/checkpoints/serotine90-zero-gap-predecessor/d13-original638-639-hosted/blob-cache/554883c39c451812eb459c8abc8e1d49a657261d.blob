import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [35378, 36100); no saved-edge completeness assumption. -/
theorem rows_35378_36100 : ValidRange rowCheck 35378 722 := by
  apply rangeCheck_sound rowCheck 35378 722
  decide +kernel

#print axioms rows_35378_36100
end UniformSixRelaxationProbe.StationaryTripleRankChecks
