import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [5776, 6498); no saved-edge completeness assumption. -/
theorem rows_5776_6498 : ValidRange rowCheck 5776 722 := by
  apply rangeCheck_sound rowCheck 5776 722
  decide +kernel

#print axioms rows_5776_6498
end UniformSixRelaxationProbe.StationaryTripleRankChecks
