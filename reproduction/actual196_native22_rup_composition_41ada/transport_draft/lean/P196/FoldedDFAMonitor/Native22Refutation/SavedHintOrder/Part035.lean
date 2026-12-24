import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [4480,4608), without altering any original hint. -/
theorem range035_checked : checkHintRange 4480 128 = true := by
  decide +kernel

#print axioms range035_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
