import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22075, 22076, 22077, 22079, 22080, 22082, 22083, 22084.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part016
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2612, by decide⟩, [6168, 5142, 6171], [true, true, true]⟩,
  ⟨⟨2613, by decide⟩, [6163, 5019, 6172], [true, true, true]⟩,
  ⟨⟨2614, by decide⟩, [6168, 5040, 6172], [true, true, true]⟩,
  ⟨⟨2616, by decide⟩, [6174, 5141, 6176], [true, true, true]⟩,
  ⟨⟨2617, by decide⟩, [6175, 5142, 6176], [true, true, true]⟩,
  ⟨⟨2619, by decide⟩, [6179, 5142, 6180], [true, true, true]⟩,
  ⟨⟨2620, by decide⟩, [6178, 5039, 6181], [true, true, true]⟩,
  ⟨⟨2621, by decide⟩, [6179, 5040, 6181], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part016
