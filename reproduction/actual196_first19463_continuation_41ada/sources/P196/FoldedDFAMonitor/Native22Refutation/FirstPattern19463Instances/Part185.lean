import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24094, 24095, 24097, 24098, 24100, 24101, 24102, 24103.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part185
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4631, by decide⟩, [9760, 5141, 9762], [true, true, true]⟩,
  ⟨⟨4632, by decide⟩, [9761, 5142, 9762], [true, true, true]⟩,
  ⟨⟨4634, by decide⟩, [9764, 5039, 9766], [true, true, true]⟩,
  ⟨⟨4635, by decide⟩, [9765, 5040, 9766], [true, true, true]⟩,
  ⟨⟨4637, by decide⟩, [9769, 5019, 9773], [true, true, true]⟩,
  ⟨⟨4638, by decide⟩, [9771, 5039, 9773], [true, true, true]⟩,
  ⟨⟨4639, by decide⟩, [9772, 5040, 9773], [true, true, true]⟩,
  ⟨⟨4640, by decide⟩, [2762, 9780, 5720], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part185
