import P196.FixedTraceK4Cut.Data

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original edge 226 to 227; bounded Boolean computation. -/
theorem checked_06 : stageB parameters masks 6=true := by
  decide +kernel

#print axioms checked_06
end N76FixedTraceK4Cut
