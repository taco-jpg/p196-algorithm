import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [54872, 55594); no saved-edge completeness assumption. -/
theorem rows_54872_55594 : ValidRange rowCheck 54872 722 := by
  apply rangeCheck_sound rowCheck 54872 722
  decide +kernel

#print axioms rows_54872_55594
end UniformSixRelaxationProbe.StationaryTripleRankChecks
