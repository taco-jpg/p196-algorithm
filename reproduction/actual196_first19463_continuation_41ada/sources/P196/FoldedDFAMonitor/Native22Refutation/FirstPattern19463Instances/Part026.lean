import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22185, 22186, 22188, 22191, 22193, 22194, 22196, 22198.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part026
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2722, by decide⟩, [6376, 5039, 6383], [true, true, true]⟩,
  ⟨⟨2723, by decide⟩, [6384, 5783, 6385], [true, true, true]⟩,
  ⟨⟨2725, by decide⟩, [6387, 5259, 6388], [true, true, true]⟩,
  ⟨⟨2728, by decide⟩, [6392, 5039, 6394], [true, true, true]⟩,
  ⟨⟨2730, by decide⟩, [6398, 5259, 6400], [true, true, true]⟩,
  ⟨⟨2731, by decide⟩, [6397, 5039, 6401], [true, true, true]⟩,
  ⟨⟨2733, by decide⟩, [6407, 5142, 6408], [true, true, true]⟩,
  ⟨⟨2735, by decide⟩, [6410, 5808, 6412], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part026
