import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Recorded

namespace UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem first_rows : Recorded.Block 0 := by decide +kernel
theorem short_filter_rows : Recorded.Block 24 := by decide +kernel
theorem transient_tail_rows : Recorded.Block 184 := by decide +kernel

#print axioms first_rows
#print axioms short_filter_rows
#print axioms transient_tail_rows
end UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot
