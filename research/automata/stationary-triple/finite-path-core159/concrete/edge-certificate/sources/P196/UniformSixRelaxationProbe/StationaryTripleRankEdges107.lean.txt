import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [77254, 77976); no saved-edge completeness assumption. -/
theorem rows_77254_77976 : ValidRange rowCheck 77254 722 := by
  apply rangeCheck_sound rowCheck 77254 722
  decide +kernel

#print axioms rows_77254_77976
end UniformSixRelaxationProbe.StationaryTripleRankChecks
