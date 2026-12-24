import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24042, 24043, 24044, 24045, 24046, 24047, 24048, 24049.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part179
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4579, by decide⟩, [5849, 6038, 9678], [true, true, true]⟩,
  ⟨⟨4580, by decide⟩, [5850, 6039, 9678], [true, true, true]⟩,
  ⟨⟨4581, by decide⟩, [5848, 5904, 9679], [true, true, true]⟩,
  ⟨⟨4582, by decide⟩, [5849, 5905, 9679], [true, true, true]⟩,
  ⟨⟨4583, by decide⟩, [5850, 5906, 9679], [true, true, true]⟩,
  ⟨⟨4584, by decide⟩, [5848, 5620, 9680], [true, true, true]⟩,
  ⟨⟨4585, by decide⟩, [5849, 5621, 9680], [true, true, true]⟩,
  ⟨⟨4586, by decide⟩, [5850, 5622, 9680], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part179
