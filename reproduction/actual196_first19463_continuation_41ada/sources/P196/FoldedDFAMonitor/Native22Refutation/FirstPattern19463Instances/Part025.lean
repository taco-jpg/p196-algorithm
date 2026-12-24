import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22177, 22178, 22179, 22180, 22181, 22182, 22183, 22184.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part025
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2714, by decide⟩, [6355, 5039, 6361], [true, true, true]⟩,
  ⟨⟨2715, by decide⟩, [6356, 5040, 6361], [true, true, true]⟩,
  ⟨⟨2716, by decide⟩, [3457, 6364, 4950], [true, false, false]⟩,
  ⟨⟨2717, by decide⟩, [3458, 6365, 4950], [true, false, false]⟩,
  ⟨⟨2718, by decide⟩, [3466, 6371, 4950], [true, false, false]⟩,
  ⟨⟨2719, by decide⟩, [3475, 6376, 4950], [true, false, false]⟩,
  ⟨⟨2720, by decide⟩, [3476, 6377, 4950], [true, false, false]⟩,
  ⟨⟨2721, by decide⟩, [6377, 5259, 6381], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part025
