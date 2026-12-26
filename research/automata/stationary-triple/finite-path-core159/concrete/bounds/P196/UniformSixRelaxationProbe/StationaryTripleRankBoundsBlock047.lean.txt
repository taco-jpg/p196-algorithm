import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [48128,49152). -/
theorem block047 : ValidRange rawBoundsCheck 48128 1024 :=
  rangeCheck_sound rawBoundsCheck 48128 1024 (by decide +kernel)

#print axioms block047
end UniformSixRelaxationProbe.StationaryTripleRankBounds
