import P196.FixedTraceK4Cut.Chunks

namespace N76FixedTraceK4Cut
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Edge220→221, actual fourth coefficient13; at most722 port cases. -/
theorem checked_00_row_13 : rowB 0 13=true := by
  decide +kernel

#print axioms checked_00_row_13
end N76FixedTraceK4Cut
