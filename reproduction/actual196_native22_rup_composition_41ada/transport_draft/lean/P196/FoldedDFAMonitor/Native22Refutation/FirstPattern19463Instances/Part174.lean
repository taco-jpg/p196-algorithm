import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23983, 23984, 23993, 23994, 23995, 23997, 23999, 24000.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part174
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4520, by decide⟩, [9543, 5039, 9545], [true, true, true]⟩,
  ⟨⟨4521, by decide⟩, [9544, 5040, 9545], [true, true, true]⟩,
  ⟨⟨4530, by decide⟩, [9558, 5259, 9559], [true, true, true]⟩,
  ⟨⟨4531, by decide⟩, [4067, 9563, 5641], [true, false, false]⟩,
  ⟨⟨4532, by decide⟩, [4068, 9564, 5641], [true, false, false]⟩,
  ⟨⟨4534, by decide⟩, [9576, 5141, 9577], [true, true, true]⟩,
  ⟨⟨4536, by decide⟩, [4083, 9584, 5641], [true, false, false]⟩,
  ⟨⟨4537, by decide⟩, [4089, 9588, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part174
