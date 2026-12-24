import P196.NeutralNineLeftCharge.Data

namespace NeutralNineLeftCharge
open N76LiteralBridge.AlternatingCharge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The first38 physical phases with both interface carries and both
physically allowed high-exit branches checked in the kernel. -/
theorem frames_first38 : ∀ t : Fin 38, FrameFacts t.val := by
  unfold FrameFacts Geometry
  decide +kernel

#print axioms frames_first38
end NeutralNineLeftCharge
