import P196.UniformSixRelaxationProbe.StationaryTripleRankBounds

namespace UniformSixRelaxationProbe.StationaryTripleRankBounds
open P196.PackedRankData
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- Literal original-ID interval [68608,69632). -/
theorem block067 : ValidRange rawBoundsCheck 68608 1024 :=
  rangeCheck_sound rawBoundsCheck 68608 1024 (by decide +kernel)

#print axioms block067
end UniformSixRelaxationProbe.StationaryTripleRankBounds
