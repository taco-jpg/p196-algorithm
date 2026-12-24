import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22650, 22651, 22652, 22653, 22655, 22656, 22657, 22658.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part072
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3187, by decide⟩, [7245, 5019, 7249], [true, true, true]⟩,
  ⟨⟨3188, by decide⟩, [7247, 5039, 7249], [true, true, true]⟩,
  ⟨⟨3189, by decide⟩, [7248, 5040, 7249], [true, true, true]⟩,
  ⟨⟨3190, by decide⟩, [1478, 7250, 5081], [true, false, false]⟩,
  ⟨⟨3192, by decide⟩, [7253, 5019, 7255], [true, true, true]⟩,
  ⟨⟨3193, by decide⟩, [1299, 7257, 5081], [true, false, false]⟩,
  ⟨⟨3194, by decide⟩, [1319, 7259, 5081], [true, false, false]⟩,
  ⟨⟨3195, by decide⟩, [1320, 7260, 5081], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part072
