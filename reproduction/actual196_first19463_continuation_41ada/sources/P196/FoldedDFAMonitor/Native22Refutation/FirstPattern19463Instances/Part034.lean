import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22293, 22294, 22295, 22296, 22297, 22298, 22299, 22300.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part034
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2830, by decide⟩, [6598, 5039, 6599], [true, true, true]⟩,
  ⟨⟨2831, by decide⟩, [3216, 6601, 4950], [true, false, false]⟩,
  ⟨⟨2832, by decide⟩, [3225, 6606, 4950], [true, false, false]⟩,
  ⟨⟨2833, by decide⟩, [3233, 6611, 4950], [true, false, false]⟩,
  ⟨⟨2834, by decide⟩, [3234, 6612, 4950], [true, false, false]⟩,
  ⟨⟨2835, by decide⟩, [6611, 5782, 6614], [true, true, true]⟩,
  ⟨⟨2836, by decide⟩, [6612, 5906, 6615], [true, true, true]⟩,
  ⟨⟨2837, by decide⟩, [6611, 5141, 6616], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part034
