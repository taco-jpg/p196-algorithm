import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22345, 22350, 22351, 22352, 22353, 22354, 22355, 22356.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part039
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2882, by decide⟩, [6676, 5040, 6679], [true, true, true]⟩,
  ⟨⟨2887, by decide⟩, [3260, 6693, 4950], [true, false, false]⟩,
  ⟨⟨2888, by decide⟩, [3261, 6694, 4950], [true, false, false]⟩,
  ⟨⟨2889, by decide⟩, [3268, 6700, 4950], [true, false, false]⟩,
  ⟨⟨2890, by decide⟩, [3277, 6706, 4950], [true, false, false]⟩,
  ⟨⟨2891, by decide⟩, [3278, 6707, 4950], [true, false, false]⟩,
  ⟨⟨2892, by decide⟩, [6707, 5906, 6709], [true, true, true]⟩,
  ⟨⟨2893, by decide⟩, [6706, 5141, 6710], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part039
