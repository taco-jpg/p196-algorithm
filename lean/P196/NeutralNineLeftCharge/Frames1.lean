import P196.NeutralNineLeftCharge.Data

namespace NeutralNineLeftCharge
open N76LiteralBridge.AlternatingCharge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The remaining38 physical phases. This split bounds the replay unit
without changing the finite proposition. -/
theorem frames_last38 : ∀ t : Fin 38, FrameFacts (t.val+38) := by
  unfold FrameFacts Geometry
  decide +kernel

#print axioms frames_last38
end NeutralNineLeftCharge
