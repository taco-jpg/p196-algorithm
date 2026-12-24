import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23819, 23820, 23821, 23824, 23825, 23826, 23827, 23828.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part161
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4356, by decide⟩, [4231, 9268, 5641], [true, false, false]⟩,
  ⟨⟨4357, by decide⟩, [4232, 9269, 5641], [true, false, false]⟩,
  ⟨⟨4358, by decide⟩, [9268, 5039, 9275], [true, true, true]⟩,
  ⟨⟨4361, by decide⟩, [3929, 9287, 5641], [true, false, false]⟩,
  ⟨⟨4362, by decide⟩, [3935, 9290, 5641], [true, false, false]⟩,
  ⟨⟨4363, by decide⟩, [3936, 9291, 5641], [true, false, false]⟩,
  ⟨⟨4364, by decide⟩, [3944, 9296, 5641], [true, false, false]⟩,
  ⟨⟨4365, by decide⟩, [3945, 9297, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part161
