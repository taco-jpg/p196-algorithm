import P196.FoldedDFAMonitor.Native22Refutation.SavedHintOrderComplete

namespace Agent104.DFASafety.Native22Refutation.RupComposition
open Std.Sat
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Allows independently proved local consequences to use the same assembly. -/
theorem unsat_negUnits_of_entails {hints : CNF α} {c : CNF.Clause α}
    (h : EntailsClause hints c) : CNF.Unsat (hints ++ negUnits c) := by
  intro a
  rw [CNF.eval_append, eval_negUnits]
  cases he : CNF.eval a hints with
  | false => rfl
  | true =>
    have hc := h a he
    rw [hc]
    rfl

theorem local_unsat_iff_entails (hints : CNF α) (c : CNF.Clause α) :
    CNF.Unsat (hints ++ negUnits c) ↔ EntailsClause hints c :=
  ⟨clause_of_unsat_negUnits hints c, unsat_negUnits_of_entails⟩

/-- Still requires every actual local consequence. No missing interval is
implicitly accepted. -/
theorem compactCore_unsat_of_actual_entailments
    (h : ∀ j : Fin 11649, EntailsClause
      ((SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause)
      (SavedTraceAccess.learnedClause j)) :
    CNF.Unsat compactCore :=
  SavedHintOrderComplete.compactCore_unsat_of_local_claims
    (fun j => unsat_negUnits_of_entails (h j))

#print axioms unsat_negUnits_of_entails
#print axioms local_unsat_iff_entails
#print axioms compactCore_unsat_of_actual_entailments
end Agent104.DFASafety.Native22Refutation.RupComposition
