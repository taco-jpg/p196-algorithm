import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22581, 22582, 22583, 22584, 22585, 22586, 22587, 22588.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part064
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3118, by decide⟩, [7126, 5019, 7143], [true, true, true]⟩,
  ⟨⟨3119, by decide⟩, [7134, 5039, 7143], [true, true, true]⟩,
  ⟨⟨3120, by decide⟩, [7135, 5040, 7143], [true, true, true]⟩,
  ⟨⟨3121, by decide⟩, [1805, 7144, 5047], [true, false, false]⟩,
  ⟨⟨3122, by decide⟩, [1825, 7151, 5047], [true, false, false]⟩,
  ⟨⟨3123, by decide⟩, [1826, 7152, 5047], [true, false, false]⟩,
  ⟨⟨3124, by decide⟩, [7151, 5258, 7156], [true, true, true]⟩,
  ⟨⟨3125, by decide⟩, [7152, 5259, 7156], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part064
