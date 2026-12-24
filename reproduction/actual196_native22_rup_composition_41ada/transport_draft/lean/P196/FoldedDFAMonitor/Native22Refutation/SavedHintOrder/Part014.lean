import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderCore

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Saved learned indices [1792,1920), without altering any original hint. -/
theorem range014_checked : checkHintRange 1792 128 = true := by
  decide +kernel

#print axioms range014_checked
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
