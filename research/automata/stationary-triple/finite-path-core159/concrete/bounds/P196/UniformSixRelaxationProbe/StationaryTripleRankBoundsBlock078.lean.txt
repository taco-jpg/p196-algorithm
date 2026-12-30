import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [79872,80896). -/
theorem block078 : ValidRange rawBoundsCheck 79872 1024 :=
  rangeCheck_sound rawBoundsCheck 79872 1024 (by decide +kernel)

#print axioms block078
end UniformSixRelaxationProbe.StationaryTripleRankBounds
