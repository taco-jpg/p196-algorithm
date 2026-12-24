import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [2688,2816), without altering any original hint. -/
theorem range021_checked : checkHintRange 2688 128 = true := by
  decide +kernel

#print axioms range021_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
