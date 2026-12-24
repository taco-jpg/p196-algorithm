import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22749, 22750, 22757, 22758, 22762, 22763, 22764, 22774.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part081
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3286, by decide⟩, [7425, 5039, 7429], [true, true, true]⟩,
  ⟨⟨3287, by decide⟩, [7426, 5040, 7429], [true, true, true]⟩,
  ⟨⟨3294, by decide⟩, [7437, 5782, 7439], [true, true, true]⟩,
  ⟨⟨3295, by decide⟩, [7430, 5019, 7444], [true, true, true]⟩,
  ⟨⟨3299, by decide⟩, [7447, 5258, 7450], [true, true, true]⟩,
  ⟨⟨3300, by decide⟩, [7447, 5039, 7451], [true, true, true]⟩,
  ⟨⟨3301, by decide⟩, [7448, 5040, 7451], [true, true, true]⟩,
  ⟨⟨3311, by decide⟩, [7459, 5783, 7461], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part081
