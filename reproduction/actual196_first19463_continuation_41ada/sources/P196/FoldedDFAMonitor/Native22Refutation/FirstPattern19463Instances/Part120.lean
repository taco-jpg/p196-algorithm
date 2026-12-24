import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23281, 23282, 23284, 23286, 23287, 23288, 23292, 23300.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part120
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3818, by decide⟩, [8310, 5783, 8311], [true, true, true]⟩,
  ⟨⟨3819, by decide⟩, [8308, 5019, 8312], [true, true, true]⟩,
  ⟨⟨3821, by decide⟩, [8319, 5142, 8320], [true, true, true]⟩,
  ⟨⟨3823, by decide⟩, [8323, 5019, 8325], [true, true, true]⟩,
  ⟨⟨3824, by decide⟩, [8326, 5141, 8327], [true, true, true]⟩,
  ⟨⟨3825, by decide⟩, [5354, 3356, 8332], [true, true, true]⟩,
  ⟨⟨3829, by decide⟩, [4530, 5359, 8332], [true, true, true]⟩,
  ⟨⟨3837, by decide⟩, [8337, 5141, 8340], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part120
