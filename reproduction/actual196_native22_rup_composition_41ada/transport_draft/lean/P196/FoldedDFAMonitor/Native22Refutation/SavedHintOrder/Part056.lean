import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [7168,7296), without altering any original hint. -/
theorem range056_checked : checkHintRange 7168 128 = true := by
  decide +kernel

#print axioms range056_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
