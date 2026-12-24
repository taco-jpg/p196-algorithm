import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22716, 22717, 22718, 22719, 22720, 22732, 22733, 22734.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part079
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3253, by decide⟩, [5159, 5783, 7386], [true, true, true]⟩,
  ⟨⟨3254, by decide⟩, [5156, 6035, 7387], [true, true, true]⟩,
  ⟨⟨3255, by decide⟩, [5158, 5141, 7389], [true, true, true]⟩,
  ⟨⟨3256, by decide⟩, [5159, 5142, 7389], [true, true, true]⟩,
  ⟨⟨3257, by decide⟩, [5158, 5039, 7392], [true, true, true]⟩,
  ⟨⟨3269, by decide⟩, [7402, 5783, 7404], [true, true, true]⟩,
  ⟨⟨3270, by decide⟩, [7399, 6035, 7405], [true, true, true]⟩,
  ⟨⟨3271, by decide⟩, [7402, 5142, 7407], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part079
