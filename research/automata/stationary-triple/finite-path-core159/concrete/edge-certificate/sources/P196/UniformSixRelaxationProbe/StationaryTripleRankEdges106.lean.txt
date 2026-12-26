import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [76532, 77254); no saved-edge completeness assumption. -/
theorem rows_76532_77254 : ValidRange rowCheck 76532 722 := by
  apply rangeCheck_sound rowCheck 76532 722
  decide +kernel

#print axioms rows_76532_77254
end UniformSixRelaxationProbe.StationaryTripleRankChecks
