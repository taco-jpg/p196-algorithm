import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22631, 22632, 22633, 22634, 22635, 22636, 22637, 22638.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part070
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3168, by decide⟩, [1672, 7217, 5047], [true, false, false]⟩,
  ⟨⟨3169, by decide⟩, [7217, 5828, 7219], [true, true, true]⟩,
  ⟨⟨3170, by decide⟩, [7214, 6035, 7220], [true, true, true]⟩,
  ⟨⟨3171, by decide⟩, [7216, 5621, 7222], [true, true, true]⟩,
  ⟨⟨3172, by decide⟩, [7217, 5622, 7222], [true, true, true]⟩,
  ⟨⟨3173, by decide⟩, [7217, 5142, 7223], [true, true, true]⟩,
  ⟨⟨3174, by decide⟩, [7208, 5019, 7226], [true, true, true]⟩,
  ⟨⟨3175, by decide⟩, [7216, 5039, 7226], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part070
