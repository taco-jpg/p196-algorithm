import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [71680,72704). -/
theorem block070 : ValidRange rawBoundsCheck 71680 1024 :=
  rangeCheck_sound rawBoundsCheck 71680 1024 (by decide +kernel)

#print axioms block070
end UniformSixRelaxationProbe.StationaryTripleRankBounds
