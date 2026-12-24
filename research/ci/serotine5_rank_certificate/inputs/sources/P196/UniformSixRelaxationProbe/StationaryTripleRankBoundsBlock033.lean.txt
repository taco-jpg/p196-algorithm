import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [33792,34816). -/
theorem block033 : ValidRange rawBoundsCheck 33792 1024 :=
  rangeCheck_sound rawBoundsCheck 33792 1024 (by decide +kernel)

#print axioms block033
end UniformSixRelaxationProbe.StationaryTripleRankBounds
