import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22037, 22038, 22039, 22040, 22041, 22042, 22043, 22044.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part012
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2574, by decide⟩, [6086, 5039, 6090], [true, true, true]⟩,
  ⟨⟨2575, by decide⟩, [6087, 5040, 6090], [true, true, true]⟩,
  ⟨⟨2576, by decide⟩, [3172, 6098, 4950], [true, false, false]⟩,
  ⟨⟨2577, by decide⟩, [3180, 6103, 4950], [true, false, false]⟩,
  ⟨⟨2578, by decide⟩, [3181, 6104, 4950], [true, false, false]⟩,
  ⟨⟨2579, by decide⟩, [3189, 6109, 4950], [true, false, false]⟩,
  ⟨⟨2580, by decide⟩, [3190, 6110, 4950], [true, false, false]⟩,
  ⟨⟨2581, by decide⟩, [6109, 5039, 6116], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part012
