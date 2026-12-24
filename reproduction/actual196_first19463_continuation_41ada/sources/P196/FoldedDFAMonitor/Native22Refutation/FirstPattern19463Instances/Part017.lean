import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22087, 22088, 22092, 22093, 22094, 22095, 22096, 22097.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part017
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2624, by decide⟩, [6184, 5258, 6187], [true, true, true]⟩,
  ⟨⟨2625, by decide⟩, [6185, 5259, 6187], [true, true, true]⟩,
  ⟨⟨2629, by decide⟩, [6195, 5019, 6203], [true, true, true]⟩,
  ⟨⟨2630, by decide⟩, [6199, 5039, 6203], [true, true, true]⟩,
  ⟨⟨2631, by decide⟩, [6200, 5040, 6203], [true, true, true]⟩,
  ⟨⟨2632, by decide⟩, [3392, 6206, 4950], [true, false, false]⟩,
  ⟨⟨2633, by decide⟩, [3400, 6212, 4950], [true, false, false]⟩,
  ⟨⟨2634, by decide⟩, [3406, 6216, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part017
