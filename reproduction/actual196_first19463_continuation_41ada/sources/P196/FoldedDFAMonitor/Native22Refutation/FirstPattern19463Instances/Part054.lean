import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22494, 22495, 22496, 22497, 22498, 22499, 22500, 22501.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part054
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3031, by decide⟩, [1077, 6967, 4961], [true, false, false]⟩,
  ⟨⟨3032, by decide⟩, [1078, 6968, 4961], [true, false, false]⟩,
  ⟨⟨3033, by decide⟩, [6968, 5906, 6969], [true, true, true]⟩,
  ⟨⟨3034, by decide⟩, [6967, 5141, 6970], [true, true, true]⟩,
  ⟨⟨3035, by decide⟩, [6968, 5142, 6970], [true, true, true]⟩,
  ⟨⟨3036, by decide⟩, [6967, 5039, 6973], [true, true, true]⟩,
  ⟨⟨3037, by decide⟩, [1079, 6974, 4961], [true, false, false]⟩,
  ⟨⟨3038, by decide⟩, [1099, 6981, 4961], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part054
