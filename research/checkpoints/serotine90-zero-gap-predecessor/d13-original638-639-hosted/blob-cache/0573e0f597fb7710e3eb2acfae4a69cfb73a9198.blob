import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [66424, 67146); no saved-edge completeness assumption. -/
theorem rows_66424_67146 : ValidRange rowCheck 66424 722 := by
  apply rangeCheck_sound rowCheck 66424 722
  decide +kernel

#print axioms rows_66424_67146
end UniformSixRelaxationProbe.StationaryTripleRankChecks
