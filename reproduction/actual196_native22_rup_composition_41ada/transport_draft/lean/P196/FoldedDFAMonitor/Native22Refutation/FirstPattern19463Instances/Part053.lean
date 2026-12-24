import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22486, 22487, 22488, 22489, 22490, 22491, 22492, 22493.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part053
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3023, by decide⟩, [6945, 5141, 6948], [true, true, true]⟩,
  ⟨⟨3024, by decide⟩, [6946, 5142, 6948], [true, true, true]⟩,
  ⟨⟨3025, by decide⟩, [1035, 6951, 4961], [true, false, false]⟩,
  ⟨⟨3026, by decide⟩, [1055, 6956, 4961], [true, false, false]⟩,
  ⟨⟨3027, by decide⟩, [1056, 6957, 4961], [true, false, false]⟩,
  ⟨⟨3028, by decide⟩, [6951, 5019, 6961], [true, true, true]⟩,
  ⟨⟨3029, by decide⟩, [6956, 5039, 6961], [true, true, true]⟩,
  ⟨⟨3030, by decide⟩, [6957, 5040, 6961], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part053
