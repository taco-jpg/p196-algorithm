import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22668, 22669, 22670, 22671, 22672, 22673, 22674, 22675.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part074
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3205, by decide⟩, [1698, 7274, 5047], [true, false, false]⟩,
  ⟨⟨3206, by decide⟩, [1699, 7275, 5047], [true, false, false]⟩,
  ⟨⟨3207, by decide⟩, [1712, 7281, 5047], [true, false, false]⟩,
  ⟨⟨3208, by decide⟩, [1715, 7283, 5047], [true, false, false]⟩,
  ⟨⟨3209, by decide⟩, [1716, 7284, 5047], [true, false, false]⟩,
  ⟨⟨3210, by decide⟩, [7273, 5808, 7286], [true, true, true]⟩,
  ⟨⟨3211, by decide⟩, [7281, 6035, 7287], [true, true, true]⟩,
  ⟨⟨3212, by decide⟩, [7283, 5905, 7288], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part074
