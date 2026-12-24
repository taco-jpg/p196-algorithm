import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [7296,7424), without altering any original hint. -/
theorem range057_checked : checkHintRange 7296 128 = true := by
  decide +kernel

#print axioms range057_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
