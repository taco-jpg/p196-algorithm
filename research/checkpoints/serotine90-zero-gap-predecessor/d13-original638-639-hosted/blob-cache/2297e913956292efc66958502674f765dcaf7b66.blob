import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [2166, 2888); no saved-edge completeness assumption. -/
theorem rows_2166_2888 : ValidRange rowCheck 2166 722 := by
  apply rangeCheck_sound rowCheck 2166 722
  decide +kernel

#print axioms rows_2166_2888
end UniformSixRelaxationProbe.StationaryTripleRankChecks
