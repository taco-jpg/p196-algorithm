import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23568, 23569, 23570, 23571, 23572, 23573, 23574, 23577.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part137
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4105, by decide⟩, [8781, 5622, 8784], [true, true, true]⟩,
  ⟨⟨4106, by decide⟩, [8780, 5141, 8785], [true, true, true]⟩,
  ⟨⟨4107, by decide⟩, [8781, 5142, 8785], [true, true, true]⟩,
  ⟨⟨4108, by decide⟩, [8780, 5258, 8786], [true, true, true]⟩,
  ⟨⟨4109, by decide⟩, [8765, 5019, 8788], [true, true, true]⟩,
  ⟨⟨4110, by decide⟩, [8780, 5039, 8788], [true, true, true]⟩,
  ⟨⟨4111, by decide⟩, [8781, 5040, 8788], [true, true, true]⟩,
  ⟨⟨4114, by decide⟩, [8792, 5141, 8794], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part137
