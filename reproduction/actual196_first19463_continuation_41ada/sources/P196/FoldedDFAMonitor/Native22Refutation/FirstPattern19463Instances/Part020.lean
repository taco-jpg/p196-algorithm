import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22117, 22118, 22119, 22120, 22121, 22122, 22124, 22125.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part020
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2654, by decide⟩, [6261, 5906, 6264], [true, true, true]⟩,
  ⟨⟨2655, by decide⟩, [6260, 5141, 6265], [true, true, true]⟩,
  ⟨⟨2656, by decide⟩, [6261, 5142, 6265], [true, true, true]⟩,
  ⟨⟨2657, by decide⟩, [6260, 5258, 6266], [true, true, true]⟩,
  ⟨⟨2658, by decide⟩, [6260, 5039, 6268], [true, true, true]⟩,
  ⟨⟨2659, by decide⟩, [6261, 5040, 6268], [true, true, true]⟩,
  ⟨⟨2661, by decide⟩, [6269, 5019, 6273], [true, true, true]⟩,
  ⟨⟨2662, by decide⟩, [6271, 5039, 6273], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part020
