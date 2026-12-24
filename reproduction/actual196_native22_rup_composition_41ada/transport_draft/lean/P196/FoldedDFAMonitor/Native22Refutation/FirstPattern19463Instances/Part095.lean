import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22926, 22927, 22928, 22929, 22930, 22931, 22932, 22933.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part095
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3463, by decide⟩, [1849, 7716, 5301], [true, false, false]⟩,
  ⟨⟨3464, by decide⟩, [1869, 7723, 5301], [true, false, false]⟩,
  ⟨⟨3465, by decide⟩, [1870, 7724, 5301], [true, false, false]⟩,
  ⟨⟨3466, by decide⟩, [7724, 5622, 7727], [true, true, true]⟩,
  ⟨⟨3467, by decide⟩, [7724, 5142, 7728], [true, true, true]⟩,
  ⟨⟨3468, by decide⟩, [7716, 5019, 7731], [true, true, true]⟩,
  ⟨⟨3469, by decide⟩, [7723, 5039, 7731], [true, true, true]⟩,
  ⟨⟨3470, by decide⟩, [7724, 5040, 7731], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part095
