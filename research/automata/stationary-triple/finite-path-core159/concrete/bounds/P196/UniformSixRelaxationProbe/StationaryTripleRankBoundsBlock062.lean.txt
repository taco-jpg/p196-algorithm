import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [63488,64512). -/
theorem block062 : ValidRange rawBoundsCheck 63488 1024 :=
  rangeCheck_sound rawBoundsCheck 63488 1024 (by decide +kernel)

#print axioms block062
end UniformSixRelaxationProbe.StationaryTripleRankBounds
