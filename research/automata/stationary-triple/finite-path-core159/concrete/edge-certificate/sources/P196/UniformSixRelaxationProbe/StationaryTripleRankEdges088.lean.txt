import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [63536, 64258); no saved-edge completeness assumption. -/
theorem rows_63536_64258 : ValidRange rowCheck 63536 722 := by
  apply rangeCheck_sound rowCheck 63536 722
  decide +kernel

#print axioms rows_63536_64258
end UniformSixRelaxationProbe.StationaryTripleRankChecks
