import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23896, 23900, 23901, 23902, 23903, 23904, 23905, 23906.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part167
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4433, by decide⟩, [9404, 5040, 9405], [true, true, true]⟩,
  ⟨⟨4437, by decide⟩, [4001, 9416, 5641], [true, false, false]⟩,
  ⟨⟨4438, by decide⟩, [4002, 9417, 5641], [true, false, false]⟩,
  ⟨⟨4439, by decide⟩, [4010, 9422, 5641], [true, false, false]⟩,
  ⟨⟨4440, by decide⟩, [4011, 9423, 5641], [true, false, false]⟩,
  ⟨⟨4441, by decide⟩, [9422, 5039, 9429], [true, true, true]⟩,
  ⟨⟨4442, by decide⟩, [9423, 5040, 9429], [true, true, true]⟩,
  ⟨⟨4443, by decide⟩, [9432, 5142, 9433], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part167
