import P196.FoldedDFAMonitor.Native22Refutation.VariableLookup

namespace Agent104.DFASafety.Native22Refutation.CoreRelabel
open LookupRepair
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem block000_exact :
    Std.Sat.CNF.relabel fastOriginalVariable compactBlock000 = selectedBlock000 := by
  decide +kernel

#print axioms block000_exact
end Agent104.DFASafety.Native22Refutation.CoreRelabel
