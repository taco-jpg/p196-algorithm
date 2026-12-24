import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22875, 22876, 22877, 22878, 22879, 22880, 22881, 22882.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part089
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3412, by decide⟩, [7566, 5141, 7587], [true, true, true]⟩,
  ⟨⟨3413, by decide⟩, [7567, 5142, 7587], [true, true, true]⟩,
  ⟨⟨3414, by decide⟩, [7566, 5258, 7588], [true, true, true]⟩,
  ⟨⟨3415, by decide⟩, [7567, 5259, 7588], [true, true, true]⟩,
  ⟨⟨3416, by decide⟩, [7566, 5039, 7590], [true, true, true]⟩,
  ⟨⟨3417, by decide⟩, [7567, 5040, 7590], [true, true, true]⟩,
  ⟨⟨3418, by decide⟩, [5228, 5808, 7592], [true, true, true]⟩,
  ⟨⟨3419, by decide⟩, [5229, 5604, 7594], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part089
