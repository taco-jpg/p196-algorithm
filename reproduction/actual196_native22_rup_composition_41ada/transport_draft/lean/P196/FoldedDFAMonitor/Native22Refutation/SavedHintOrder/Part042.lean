import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [5376,5504), without altering any original hint. -/
theorem range042_checked : checkHintRange 5376 128 = true := by
  decide +kernel

#print axioms range042_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
