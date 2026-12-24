import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23730, 23731, 23732, 23733, 23734, 23735, 23736, 23739.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part152
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4267, by decide⟩, [3905, 9080, 5641], [true, false, false]⟩,
  ⟨⟨4268, by decide⟩, [3913, 9084, 5641], [true, false, false]⟩,
  ⟨⟨4269, by decide⟩, [3922, 9089, 5641], [true, false, false]⟩,
  ⟨⟨4270, by decide⟩, [3923, 9090, 5641], [true, false, false]⟩,
  ⟨⟨4271, by decide⟩, [9080, 5604, 9093], [true, true, true]⟩,
  ⟨⟨4272, by decide⟩, [9089, 5039, 9097], [true, true, true]⟩,
  ⟨⟨4273, by decide⟩, [9090, 5040, 9097], [true, true, true]⟩,
  ⟨⟨4276, by decide⟩, [9101, 5141, 9103], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part152
