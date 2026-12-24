import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [77976, 78698); no saved-edge completeness assumption. -/
theorem rows_77976_78698 : ValidRange rowCheck 77976 722 := by
  apply rangeCheck_sound rowCheck 77976 722
  decide +kernel

#print axioms rows_77976_78698
end UniformSixRelaxationProbe.StationaryTripleRankChecks
