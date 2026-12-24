import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import P196.FoldedDFAMonitor.Native22Refutation.TraceData
import Std.Tactic.BVDecide.LRAT.Checker

/-! Kernel verification of the actual saved native22 refutation.
The original DFA-to-CNF semantic implication is a separate obligation.
No native_decide, ofReduceBool, external oracle, or custom axiom is used. -/
namespace Agent104.DFASafety.Native22Refutation
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

#check Std.Tactic.BVDecide.LRAT.check_sound

theorem core_relabel_exact :
    compactCore.relabel originalVariable = selectedCore := by
  rfl

#check core_relabel_exact

theorem compactCore_checked :
    Std.Tactic.BVDecide.LRAT.check certificate compactCore = true := by
  decide +kernel

#check compactCore_checked

theorem compactCore_unsat : compactCore.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound certificate compactCore compactCore_checked

theorem selectedCore_unsat : selectedCore.Unsat := by
  rw [← core_relabel_exact]
  exact Std.Sat.CNF.unsat_relabel originalVariable compactCore_unsat

#print axioms core_relabel_exact
#print axioms compactCore_checked
#print axioms compactCore_unsat
#print axioms selectedCore_unsat
end Agent104.DFASafety.Native22Refutation
