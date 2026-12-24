import P196.FixedTraceK4Cut.Data

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original edge 227 to 0; bounded Boolean computation. -/
theorem checked_07 : stageB parameters masks 7=true := by
  decide +kernel

#print axioms checked_07
end N76FixedTraceK4Cut
