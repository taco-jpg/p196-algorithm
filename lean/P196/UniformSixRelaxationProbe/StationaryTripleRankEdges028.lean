import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [20216, 20938); no saved-edge completeness assumption. -/
theorem rows_20216_20938 : ValidRange rowCheck 20216 722 := by
  apply rangeCheck_sound rowCheck 20216 722
  decide +kernel

#print axioms rows_20216_20938
end UniformSixRelaxationProbe.StationaryTripleRankChecks
