import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [55296,56320). -/
theorem block054 : ValidRange rawBoundsCheck 55296 1024 :=
  rangeCheck_sound rawBoundsCheck 55296 1024 (by decide +kernel)

#print axioms block054
end UniformSixRelaxationProbe.StationaryTripleRankBounds
