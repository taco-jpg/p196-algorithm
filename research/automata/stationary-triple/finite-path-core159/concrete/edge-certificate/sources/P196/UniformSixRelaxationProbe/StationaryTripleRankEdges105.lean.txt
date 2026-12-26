import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [75810, 76532); no saved-edge completeness assumption. -/
theorem rows_75810_76532 : ValidRange rowCheck 75810 722 := by
  apply rangeCheck_sound rowCheck 75810 722
  decide +kernel

#print axioms rows_75810_76532
end UniformSixRelaxationProbe.StationaryTripleRankChecks
