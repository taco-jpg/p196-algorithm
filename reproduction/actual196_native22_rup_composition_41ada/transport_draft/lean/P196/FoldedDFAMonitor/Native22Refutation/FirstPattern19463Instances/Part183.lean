import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24077, 24078, 24079, 24080, 24081, 24082, 24083, 24084.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part183
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4614, by decide⟩, [9729, 5039, 9730], [true, true, true]⟩,
  ⟨⟨4615, by decide⟩, [2732, 9736, 5720], [true, false, false]⟩,
  ⟨⟨4616, by decide⟩, [2733, 9737, 5720], [true, false, false]⟩,
  ⟨⟨4617, by decide⟩, [2734, 9738, 5720], [true, false, false]⟩,
  ⟨⟨4618, by decide⟩, [2735, 9739, 5720], [true, false, false]⟩,
  ⟨⟨4619, by decide⟩, [2740, 9743, 5720], [true, false, false]⟩,
  ⟨⟨4620, by decide⟩, [2741, 9744, 5720], [true, false, false]⟩,
  ⟨⟨4621, by decide⟩, [2744, 9747, 5720], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part183
