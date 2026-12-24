import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22368, 22369, 22370, 22381, 22382, 22383, 22384, 22385.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part041
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2905, by decide⟩, [6723, 5142, 6724], [true, true, true]⟩,
  ⟨⟨2906, by decide⟩, [6730, 5621, 6732], [true, true, true]⟩,
  ⟨⟨2907, by decide⟩, [6731, 5622, 6732], [true, true, true]⟩,
  ⟨⟨2918, by decide⟩, [3282, 6753, 4950], [true, false, false]⟩,
  ⟨⟨2919, by decide⟩, [3290, 6758, 4950], [true, false, false]⟩,
  ⟨⟨2920, by decide⟩, [3291, 6759, 4950], [true, false, false]⟩,
  ⟨⟨2921, by decide⟩, [3299, 6764, 4950], [true, false, false]⟩,
  ⟨⟨2922, by decide⟩, [3300, 6765, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part041
