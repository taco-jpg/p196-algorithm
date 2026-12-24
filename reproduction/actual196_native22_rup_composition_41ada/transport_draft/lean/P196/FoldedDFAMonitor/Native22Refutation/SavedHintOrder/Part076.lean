import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [9728,9856), without altering any original hint. -/
theorem range076_checked : checkHintRange 9728 128 = true := by
  decide +kernel

#print axioms range076_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
