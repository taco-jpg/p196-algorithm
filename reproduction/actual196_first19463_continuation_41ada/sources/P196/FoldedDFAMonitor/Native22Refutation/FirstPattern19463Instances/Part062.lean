import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22565, 22566, 22567, 22568, 22569, 22570, 22571, 22572.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part062
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3102, by decide⟩, [1782, 7119, 5047], [true, false, false]⟩,
  ⟨⟨3103, by decide⟩, [7118, 5905, 7121], [true, true, true]⟩,
  ⟨⟨3104, by decide⟩, [7111, 5019, 7125], [true, true, true]⟩,
  ⟨⟨3105, by decide⟩, [7118, 5039, 7125], [true, true, true]⟩,
  ⟨⟨3106, by decide⟩, [7119, 5040, 7125], [true, true, true]⟩,
  ⟨⟨3107, by decide⟩, [1783, 7126, 5047], [true, false, false]⟩,
  ⟨⟨3108, by decide⟩, [1800, 7132, 5047], [true, false, false]⟩,
  ⟨⟨3109, by decide⟩, [1803, 7134, 5047], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part062
