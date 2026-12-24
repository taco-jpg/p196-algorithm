import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24009, 24011, 24012, 24014, 24015, 24019, 24023, 24024.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part176
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4546, by decide⟩, [9595, 5040, 9602], [true, true, true]⟩,
  ⟨⟨4548, by decide⟩, [9609, 5141, 9611], [true, true, true]⟩,
  ⟨⟨4549, by decide⟩, [9610, 5142, 9611], [true, true, true]⟩,
  ⟨⟨4551, by decide⟩, [9613, 5039, 9615], [true, true, true]⟩,
  ⟨⟨4552, by decide⟩, [9614, 5040, 9615], [true, true, true]⟩,
  ⟨⟨4556, by decide⟩, [9616, 5019, 9625], [true, true, true]⟩,
  ⟨⟨4560, by decide⟩, [9631, 5141, 9632], [true, true, true]⟩,
  ⟨⟨4561, by decide⟩, [2696, 9647, 5720], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part176
