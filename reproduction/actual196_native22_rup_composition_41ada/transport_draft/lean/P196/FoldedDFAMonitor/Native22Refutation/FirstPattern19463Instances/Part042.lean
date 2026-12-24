import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22386, 22387, 22388, 22389, 22390, 22391, 22392, 22394.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part042
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2923, by decide⟩, [6764, 5782, 6767], [true, true, true]⟩,
  ⟨⟨2924, by decide⟩, [6765, 5783, 6767], [true, true, true]⟩,
  ⟨⟨2925, by decide⟩, [6765, 5906, 6768], [true, true, true]⟩,
  ⟨⟨2926, by decide⟩, [6764, 5141, 6769], [true, true, true]⟩,
  ⟨⟨2927, by decide⟩, [6765, 5142, 6769], [true, true, true]⟩,
  ⟨⟨2928, by decide⟩, [6764, 5039, 6772], [true, true, true]⟩,
  ⟨⟨2929, by decide⟩, [6765, 5040, 6772], [true, true, true]⟩,
  ⟨⟨2931, by decide⟩, [6773, 5019, 6777], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part042
