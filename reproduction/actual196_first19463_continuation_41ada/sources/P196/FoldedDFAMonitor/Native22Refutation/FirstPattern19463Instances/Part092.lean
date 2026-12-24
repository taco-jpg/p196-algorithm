import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22899, 22900, 22901, 22902, 22903, 22904, 22905, 22908.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part092
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3436, by decide⟩, [3103, 7629, 5219], [true, false, false]⟩,
  ⟨⟨3437, by decide⟩, [3123, 7636, 5219], [true, false, false]⟩,
  ⟨⟨3438, by decide⟩, [3124, 7637, 5219], [true, false, false]⟩,
  ⟨⟨3439, by decide⟩, [7637, 5622, 7640], [true, true, true]⟩,
  ⟨⟨3440, by decide⟩, [7629, 5019, 7644], [true, true, true]⟩,
  ⟨⟨3441, by decide⟩, [7636, 5039, 7644], [true, true, true]⟩,
  ⟨⟨3442, by decide⟩, [7637, 5040, 7644], [true, true, true]⟩,
  ⟨⟨3445, by decide⟩, [5272, 5258, 7671], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part092
