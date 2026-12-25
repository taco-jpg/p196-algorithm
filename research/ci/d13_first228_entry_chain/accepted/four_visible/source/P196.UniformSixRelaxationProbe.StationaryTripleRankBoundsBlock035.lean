import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [35840,36864). -/
theorem block035 : ValidRange rawBoundsCheck 35840 1024 :=
  rangeCheck_sound rawBoundsCheck 35840 1024 (by decide +kernel)

#print axioms block035
end UniformSixRelaxationProbe.StationaryTripleRankBounds
