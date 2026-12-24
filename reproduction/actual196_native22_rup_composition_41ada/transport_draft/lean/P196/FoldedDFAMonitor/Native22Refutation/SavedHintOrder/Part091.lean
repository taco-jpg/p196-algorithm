import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [11648,11649), without altering any original hint. -/
theorem range091_checked : checkHintRange 11648 1 = true := by
  decide +kernel

#print axioms range091_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
