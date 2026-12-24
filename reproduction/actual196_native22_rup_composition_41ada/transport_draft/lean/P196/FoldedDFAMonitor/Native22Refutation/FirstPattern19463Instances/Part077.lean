import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22694, 22695, 22696, 22697, 22698, 22699, 22700, 22701.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part077
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3231, by decide⟩, [7320, 5906, 7322], [true, true, true]⟩,
  ⟨⟨3232, by decide⟩, [7319, 5621, 7323], [true, true, true]⟩,
  ⟨⟨3233, by decide⟩, [7320, 5622, 7323], [true, true, true]⟩,
  ⟨⟨3234, by decide⟩, [7319, 5141, 7324], [true, true, true]⟩,
  ⟨⟨3235, by decide⟩, [7320, 5142, 7324], [true, true, true]⟩,
  ⟨⟨3236, by decide⟩, [7319, 5258, 7325], [true, true, true]⟩,
  ⟨⟨3237, by decide⟩, [7320, 5259, 7325], [true, true, true]⟩,
  ⟨⟨3238, by decide⟩, [7312, 5019, 7327], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part077
