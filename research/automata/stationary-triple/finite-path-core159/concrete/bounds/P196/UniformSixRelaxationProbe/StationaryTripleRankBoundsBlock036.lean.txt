import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [36864,37888). -/
theorem block036 : ValidRange rawBoundsCheck 36864 1024 :=
  rangeCheck_sound rawBoundsCheck 36864 1024 (by decide +kernel)

#print axioms block036
end UniformSixRelaxationProbe.StationaryTripleRankBounds
