import P196.FixedTraceK4Cut.Data

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original edge 222 to 223; bounded Boolean computation. -/
theorem checked_02 : stageB parameters masks 2=true := by
  decide +kernel

#print axioms checked_02
end N76FixedTraceK4Cut
