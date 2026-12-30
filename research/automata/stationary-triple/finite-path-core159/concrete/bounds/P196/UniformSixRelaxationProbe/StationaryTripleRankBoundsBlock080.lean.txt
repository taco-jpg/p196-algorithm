import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [81920,82308). -/
theorem block080 : ValidRange rawBoundsCheck 81920 388 :=
  rangeCheck_sound rawBoundsCheck 81920 388 (by decide +kernel)

#print axioms block080
end UniformSixRelaxationProbe.StationaryTripleRankBounds
