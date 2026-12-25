import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix174
open N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The finite relaxed opening survives; this is not an actual First228 witness. -/
theorem third16_survives_relaxed_opening : layers [[17,4,16]] 45 ≠ [] := by
  decide +kernel

#print axioms third16_survives_relaxed_opening
end N228RootPrefix174
