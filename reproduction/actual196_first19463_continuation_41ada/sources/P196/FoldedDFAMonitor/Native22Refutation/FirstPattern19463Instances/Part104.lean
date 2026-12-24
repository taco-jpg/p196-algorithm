import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23044, 23045, 23047, 23048, 23052, 23053, 23054, 23058.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part104
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3581, by decide⟩, [7914, 5039, 7916], [true, true, true]⟩,
  ⟨⟨3582, by decide⟩, [7915, 5040, 7916], [true, true, true]⟩,
  ⟨⟨3584, by decide⟩, [7918, 5141, 7920], [true, true, true]⟩,
  ⟨⟨3585, by decide⟩, [7919, 5142, 7920], [true, true, true]⟩,
  ⟨⟨3589, by decide⟩, [7927, 5019, 7933], [true, true, true]⟩,
  ⟨⟨3590, by decide⟩, [7930, 5039, 7933], [true, true, true]⟩,
  ⟨⟨3591, by decide⟩, [7931, 5040, 7933], [true, true, true]⟩,
  ⟨⟨3595, by decide⟩, [7938, 5142, 7939], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part104
