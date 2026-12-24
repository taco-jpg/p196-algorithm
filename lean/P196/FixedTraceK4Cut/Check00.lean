import P196.FixedTraceK4Cut.Data

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original edge 220 to 221; bounded Boolean computation. -/
theorem checked_00 : stageB parameters masks 0=true := by
  decide +kernel

#print axioms checked_00
end N76FixedTraceK4Cut
