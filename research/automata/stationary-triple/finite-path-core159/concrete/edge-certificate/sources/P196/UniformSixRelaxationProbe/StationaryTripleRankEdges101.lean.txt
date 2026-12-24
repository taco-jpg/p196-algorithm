import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks

namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact interval [72922, 73644); no saved-edge completeness assumption. -/
theorem rows_72922_73644 : ValidRange rowCheck 72922 722 := by
  apply rangeCheck_sound rowCheck 72922 722
  decide +kernel

#print axioms rows_72922_73644
end UniformSixRelaxationProbe.StationaryTripleRankChecks
