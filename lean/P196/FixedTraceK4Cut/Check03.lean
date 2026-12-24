import P196.FixedTraceK4Cut.Data

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Original edge 223 to 224; bounded Boolean computation. -/
theorem checked_03 : stageB parameters masks 3=true := by
  decide +kernel

#print axioms checked_03
end N76FixedTraceK4Cut
