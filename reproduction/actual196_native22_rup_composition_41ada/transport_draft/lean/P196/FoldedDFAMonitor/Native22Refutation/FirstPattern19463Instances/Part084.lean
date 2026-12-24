import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22811, 22812, 22813, 22814, 22821, 22822, 22823, 22840.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part084
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3348, by decide⟩, [5202, 5141, 7507], [true, true, true]⟩,
  ⟨⟨3349, by decide⟩, [5203, 5142, 7507], [true, true, true]⟩,
  ⟨⟨3350, by decide⟩, [5202, 5258, 7508], [true, true, true]⟩,
  ⟨⟨3351, by decide⟩, [5203, 5259, 7508], [true, true, true]⟩,
  ⟨⟨3358, by decide⟩, [7509, 5019, 7523], [true, true, true]⟩,
  ⟨⟨3359, by decide⟩, [7516, 5039, 7523], [true, true, true]⟩,
  ⟨⟨3360, by decide⟩, [7517, 5040, 7523], [true, true, true]⟩,
  ⟨⟨3377, by decide⟩, [7530, 6035, 7535], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part084
