import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22158, 22160, 22161, 22162, 22164, 22166, 22167, 22176.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part024
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2695, by decide⟩, [6319, 5040, 6327], [true, true, true]⟩,
  ⟨⟨2697, by decide⟩, [6328, 5019, 6332], [true, true, true]⟩,
  ⟨⟨2698, by decide⟩, [6330, 5039, 6332], [true, true, true]⟩,
  ⟨⟨2699, by decide⟩, [6331, 5040, 6332], [true, true, true]⟩,
  ⟨⟨2701, by decide⟩, [6334, 5142, 6335], [true, true, true]⟩,
  ⟨⟨2703, by decide⟩, [6337, 5039, 6339], [true, true, true]⟩,
  ⟨⟨2704, by decide⟩, [6338, 5040, 6339], [true, true, true]⟩,
  ⟨⟨2713, by decide⟩, [6355, 5141, 6359], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part024
