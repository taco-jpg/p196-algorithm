import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22684, 22687, 22688, 22689, 22690, 22691, 22692, 22693.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part076
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3221, by decide⟩, [7284, 5040, 7293], [true, true, true]⟩,
  ⟨⟨3224, by decide⟩, [7295, 5019, 7299], [true, true, true]⟩,
  ⟨⟨3225, by decide⟩, [7297, 5039, 7299], [true, true, true]⟩,
  ⟨⟨3226, by decide⟩, [7298, 5040, 7299], [true, true, true]⟩,
  ⟨⟨3227, by decide⟩, [1739, 7312, 5047], [true, false, false]⟩,
  ⟨⟨3228, by decide⟩, [1759, 7319, 5047], [true, false, false]⟩,
  ⟨⟨3229, by decide⟩, [1760, 7320, 5047], [true, false, false]⟩,
  ⟨⟨3230, by decide⟩, [7319, 5905, 7322], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part076
