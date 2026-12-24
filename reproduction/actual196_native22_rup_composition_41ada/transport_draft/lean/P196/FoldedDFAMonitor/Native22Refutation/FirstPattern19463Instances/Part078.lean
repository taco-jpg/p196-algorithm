import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22702, 22703, 22704, 22706, 22708, 22713, 22714, 22715.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part078
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3239, by decide⟩, [7319, 5039, 7327], [true, true, true]⟩,
  ⟨⟨3240, by decide⟩, [7320, 5040, 7327], [true, true, true]⟩,
  ⟨⟨3241, by decide⟩, [7339, 5019, 7341], [true, true, true]⟩,
  ⟨⟨3243, by decide⟩, [7343, 5141, 7344], [true, true, true]⟩,
  ⟨⟨3245, by decide⟩, [7351, 5019, 7353], [true, true, true]⟩,
  ⟨⟨3250, by decide⟩, [7379, 5142, 7382], [true, true, true]⟩,
  ⟨⟨3251, by decide⟩, [7358, 5019, 7384], [true, true, true]⟩,
  ⟨⟨3252, by decide⟩, [7379, 5040, 7384], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part078
