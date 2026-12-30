import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [36100, 36822); no saved-edge completeness assumption. -/
theorem rows_36100_36822 : ValidRange rowCheck 36100 722 := by
  apply rangeCheck_sound rowCheck 36100 722
  decide +kernel

#print axioms rows_36100_36822
end UniformSixRelaxationProbe.StationaryTripleRankChecks
