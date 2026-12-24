import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [75776,76800). -/
theorem block074 : ValidRange rawBoundsCheck 75776 1024 :=
  rangeCheck_sound rawBoundsCheck 75776 1024 (by decide +kernel)

#print axioms block074
end UniformSixRelaxationProbe.StationaryTripleRankBounds
