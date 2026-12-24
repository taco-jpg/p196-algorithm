import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23837, 23839, 23840, 23843, 23844, 23861, 23862, 23863.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part163
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4374, by decide⟩, [9297, 5040, 9303], [true, true, true]⟩,
  ⟨⟨4376, by decide⟩, [9305, 5141, 9307], [true, true, true]⟩,
  ⟨⟨4377, by decide⟩, [9306, 5142, 9307], [true, true, true]⟩,
  ⟨⟨4380, by decide⟩, [9309, 5039, 9311], [true, true, true]⟩,
  ⟨⟨4381, by decide⟩, [9310, 5040, 9311], [true, true, true]⟩,
  ⟨⟨4398, by decide⟩, [9340, 5141, 9342], [true, true, true]⟩,
  ⟨⟨4399, by decide⟩, [9341, 5142, 9342], [true, true, true]⟩,
  ⟨⟨4400, by decide⟩, [3950, 9344, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part163
