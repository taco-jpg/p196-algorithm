import P196.FoldedDFAMonitor.Native22Refutation.SavedTraceAssembly
import P196.FoldedDFAMonitor.Native22Refutation.FirstSavedConsequence
import P196.FoldedDFAMonitor.Native22Refutation.SavedRupControl31111

namespace Agent104.DFASafety.Native22Refutation.SavedLocalBindings
open Std.Sat
open SavedTraceAccess SavedTraceAssembly RupComposition
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def localFormula (j : Fin 11649) : CNF Nat :=
  (savedHintIndices j).map savedClause ++ negUnits (learnedClause j)

/-- Only a literal binding; the existing first local RUP proof is reused below. -/
theorem first_formula_exact :
    localFormula ⟨0, by decide⟩ =
      FirstSavedConsequence.savedHints ++
        negUnits FirstSavedConsequence.savedLearned := by
  decide +kernel

theorem first_local_unsat : CNF.Unsat (localFormula ⟨0, by decide⟩) := by
  rw [first_formula_exact]
  exact FirstSavedConsequence.first_saved_local_unsat

/-- All26 original ordered final hints are selected from the actual saved trace.
No new RUP reduction is run by this formula equality. -/
theorem final_formula_exact :
    localFormula ⟨11648, by decide⟩ =
      SavedStep31111.savedHints ++ negUnits SavedStep31111.savedLearned := by
  decide +kernel

theorem final_local_unsat :
    CNF.Unsat (localFormula ⟨11648, by decide⟩) := by
  rw [final_formula_exact]
  exact SavedStep31111.saved_local_unsat

#print axioms first_formula_exact
#print axioms first_local_unsat
#print axioms final_formula_exact
#print axioms final_local_unsat
end Agent104.DFASafety.Native22Refutation.SavedLocalBindings
