import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [19494, 20216); no saved-edge completeness assumption. -/
theorem rows_19494_20216 : ValidRange rowCheck 19494 722 := by
  apply rangeCheck_sound rowCheck 19494 722
  decide +kernel

#print axioms rows_19494_20216
end UniformSixRelaxationProbe.StationaryTripleRankChecks
