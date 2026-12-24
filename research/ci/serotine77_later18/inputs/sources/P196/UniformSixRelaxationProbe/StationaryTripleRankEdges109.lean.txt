import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [78698, 79420); no saved-edge completeness assumption. -/
theorem rows_78698_79420 : ValidRange rowCheck 78698 722 := by
  apply rangeCheck_sound rowCheck 78698 722
  decide +kernel

#print axioms rows_78698_79420
end UniformSixRelaxationProbe.StationaryTripleRankChecks
