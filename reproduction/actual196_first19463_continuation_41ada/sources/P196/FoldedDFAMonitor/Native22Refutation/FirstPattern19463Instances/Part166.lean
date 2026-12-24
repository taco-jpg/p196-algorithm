import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23886, 23887, 23888, 23889, 23890, 23892, 23893, 23895.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part166
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4423, by decide⟩, [3989, 9391, 5641], [true, false, false]⟩,
  ⟨⟨4424, by decide⟩, [9390, 5905, 9393], [true, true, true]⟩,
  ⟨⟨4425, by decide⟩, [9391, 5142, 9394], [true, true, true]⟩,
  ⟨⟨4426, by decide⟩, [9390, 5039, 9397], [true, true, true]⟩,
  ⟨⟨4427, by decide⟩, [9391, 5040, 9397], [true, true, true]⟩,
  ⟨⟨4429, by decide⟩, [9399, 5141, 9401], [true, true, true]⟩,
  ⟨⟨4430, by decide⟩, [9400, 5142, 9401], [true, true, true]⟩,
  ⟨⟨4432, by decide⟩, [9403, 5039, 9405], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part166
