import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24209, 24210, 24211, 24212, 24213, 24214, 24215, 24216.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part198
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4746, by decide⟩, [10146, 5141, 10151], [true, true, true]⟩,
  ⟨⟨4747, by decide⟩, [10147, 5142, 10151], [true, true, true]⟩,
  ⟨⟨4748, by decide⟩, [10146, 5039, 10154], [true, true, true]⟩,
  ⟨⟨4749, by decide⟩, [10147, 5040, 10154], [true, true, true]⟩,
  ⟨⟨4750, by decide⟩, [2266, 10159, 5916], [true, false, false]⟩,
  ⟨⟨4751, by decide⟩, [10159, 5040, 10163], [true, true, true]⟩,
  ⟨⟨4752, by decide⟩, [2287, 10170, 5916], [true, false, false]⟩,
  ⟨⟨4753, by decide⟩, [2288, 10171, 5916], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part198
