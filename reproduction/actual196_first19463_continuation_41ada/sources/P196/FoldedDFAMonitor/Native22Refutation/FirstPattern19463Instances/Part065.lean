import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22589, 22590, 22591, 22592, 22593, 22594, 22595, 22596.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part065
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3126, by decide⟩, [7144, 5019, 7158], [true, true, true]⟩,
  ⟨⟨3127, by decide⟩, [7151, 5039, 7158], [true, true, true]⟩,
  ⟨⟨3128, by decide⟩, [1585, 7159, 5047], [true, false, false]⟩,
  ⟨⟨3129, by decide⟩, [1605, 7166, 5047], [true, false, false]⟩,
  ⟨⟨3130, by decide⟩, [1606, 7167, 5047], [true, false, false]⟩,
  ⟨⟨3131, by decide⟩, [7166, 5905, 7169], [true, true, true]⟩,
  ⟨⟨3132, by decide⟩, [7166, 5621, 7170], [true, true, true]⟩,
  ⟨⟨3133, by decide⟩, [7159, 5019, 7174], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part065
