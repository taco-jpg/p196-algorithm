import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22395, 22396, 22398, 22399, 22401, 22402, 22405, 22406.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part043
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2932, by decide⟩, [6775, 5039, 6777], [true, true, true]⟩,
  ⟨⟨2933, by decide⟩, [6776, 5040, 6777], [true, true, true]⟩,
  ⟨⟨2935, by decide⟩, [6779, 5141, 6781], [true, true, true]⟩,
  ⟨⟨2936, by decide⟩, [6780, 5142, 6781], [true, true, true]⟩,
  ⟨⟨2938, by decide⟩, [6783, 5039, 6785], [true, true, true]⟩,
  ⟨⟨2939, by decide⟩, [6784, 5040, 6785], [true, true, true]⟩,
  ⟨⟨2942, by decide⟩, [6787, 5141, 6789], [true, true, true]⟩,
  ⟨⟨2943, by decide⟩, [6788, 5142, 6789], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part043
