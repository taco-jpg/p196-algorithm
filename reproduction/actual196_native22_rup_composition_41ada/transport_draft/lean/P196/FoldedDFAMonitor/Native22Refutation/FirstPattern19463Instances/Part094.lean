import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22918, 22919, 22920, 22921, 22922, 22923, 22924, 22925.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part094
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3455, by decide⟩, [1827, 7702, 5301], [true, false, false]⟩,
  ⟨⟨3456, by decide⟩, [1847, 7708, 5301], [true, false, false]⟩,
  ⟨⟨3457, by decide⟩, [1848, 7709, 5301], [true, false, false]⟩,
  ⟨⟨3458, by decide⟩, [7708, 5782, 7711], [true, true, true]⟩,
  ⟨⟨3459, by decide⟩, [7709, 5783, 7711], [true, true, true]⟩,
  ⟨⟨3460, by decide⟩, [7702, 5019, 7715], [true, true, true]⟩,
  ⟨⟨3461, by decide⟩, [7708, 5039, 7715], [true, true, true]⟩,
  ⟨⟨3462, by decide⟩, [7709, 5040, 7715], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part094
