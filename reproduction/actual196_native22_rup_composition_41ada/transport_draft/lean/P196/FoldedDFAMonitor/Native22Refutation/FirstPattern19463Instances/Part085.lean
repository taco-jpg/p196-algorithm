import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22841, 22842, 22843, 22844, 22845, 22846, 22847, 22848.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part085
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3378, by decide⟩, [7533, 6039, 7535], [true, true, true]⟩,
  ⟨⟨3379, by decide⟩, [7533, 5906, 7536], [true, true, true]⟩,
  ⟨⟨3380, by decide⟩, [7532, 5621, 7537], [true, true, true]⟩,
  ⟨⟨3381, by decide⟩, [7533, 5622, 7537], [true, true, true]⟩,
  ⟨⟨3382, by decide⟩, [7532, 5141, 7538], [true, true, true]⟩,
  ⟨⟨3383, by decide⟩, [7533, 5142, 7538], [true, true, true]⟩,
  ⟨⟨3384, by decide⟩, [7524, 5019, 7541], [true, true, true]⟩,
  ⟨⟨3385, by decide⟩, [7532, 5039, 7541], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part085
