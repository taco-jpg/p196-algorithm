import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22659, 22660, 22661, 22662, 22664, 22665, 22666, 22667.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part073
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3196, by decide⟩, [7257, 5019, 7261], [true, true, true]⟩,
  ⟨⟨3197, by decide⟩, [7259, 5039, 7261], [true, true, true]⟩,
  ⟨⟨3198, by decide⟩, [7260, 5040, 7261], [true, true, true]⟩,
  ⟨⟨3199, by decide⟩, [1337, 7264, 5081], [true, false, false]⟩,
  ⟨⟨3201, by decide⟩, [7266, 5019, 7269], [true, true, true]⟩,
  ⟨⟨3202, by decide⟩, [7268, 5039, 7269], [true, true, true]⟩,
  ⟨⟨3203, by decide⟩, [1695, 7272, 5047], [true, false, false]⟩,
  ⟨⟨3204, by decide⟩, [1696, 7273, 5047], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part073
