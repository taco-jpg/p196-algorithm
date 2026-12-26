import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Definitions

namespace UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Block000
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem certified : OriginalSeedQuery12Tuple.SeedBlock 0 := by
  decide +kernel

#print axioms certified
end UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Block000
