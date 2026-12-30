import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [27648,28672). -/
theorem block027 : ValidRange rawBoundsCheck 27648 1024 :=
  rangeCheck_sound rawBoundsCheck 27648 1024 (by decide +kernel)

#print axioms block027
end UniformSixRelaxationProbe.StationaryTripleRankBounds
