import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23748, 23749, 23750, 23751, 23752, 23753, 23754, 23755.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part154
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4285, by decide⟩, [5662, 5141, 9112], [true, true, true]⟩,
  ⟨⟨4286, by decide⟩, [5663, 5142, 9112], [true, true, true]⟩,
  ⟨⟨4287, by decide⟩, [5645, 5019, 9115], [true, true, true]⟩,
  ⟨⟨4288, by decide⟩, [5662, 5039, 9115], [true, true, true]⟩,
  ⟨⟨4289, by decide⟩, [5663, 5040, 9115], [true, true, true]⟩,
  ⟨⟨4290, by decide⟩, [5684, 5039, 9119], [true, true, true]⟩,
  ⟨⟨4291, by decide⟩, [5685, 5040, 9119], [true, true, true]⟩,
  ⟨⟨4292, by decide⟩, [4122, 9120, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part154
