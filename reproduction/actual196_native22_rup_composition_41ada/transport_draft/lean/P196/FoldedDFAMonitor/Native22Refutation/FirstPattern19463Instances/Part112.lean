import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23128, 23129, 23130, 23131, 23132, 23133, 23134, 23135.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part112
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3665, by decide⟩, [8106, 5906, 8109], [true, true, true]⟩,
  ⟨⟨3666, by decide⟩, [8105, 5141, 8110], [true, true, true]⟩,
  ⟨⟨3667, by decide⟩, [8106, 5142, 8110], [true, true, true]⟩,
  ⟨⟨3668, by decide⟩, [8105, 5258, 8111], [true, true, true]⟩,
  ⟨⟨3669, by decide⟩, [8106, 5259, 8111], [true, true, true]⟩,
  ⟨⟨3670, by decide⟩, [8098, 5019, 8113], [true, true, true]⟩,
  ⟨⟨3671, by decide⟩, [8105, 5039, 8113], [true, true, true]⟩,
  ⟨⟨3672, by decide⟩, [8106, 5040, 8113], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part112
