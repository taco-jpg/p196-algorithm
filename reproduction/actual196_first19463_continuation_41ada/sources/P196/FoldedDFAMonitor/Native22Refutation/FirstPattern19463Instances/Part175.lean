import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24001, 24002, 24003, 24004, 24005, 24006, 24007, 24008.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part175
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4538, by decide⟩, [4090, 9589, 5641], [true, false, false]⟩,
  ⟨⟨4539, by decide⟩, [4098, 9594, 5641], [true, false, false]⟩,
  ⟨⟨4540, by decide⟩, [4099, 9595, 5641], [true, false, false]⟩,
  ⟨⟨4541, by decide⟩, [9594, 5782, 9597], [true, true, true]⟩,
  ⟨⟨4542, by decide⟩, [9595, 5906, 9598], [true, true, true]⟩,
  ⟨⟨4543, by decide⟩, [9594, 5141, 9599], [true, true, true]⟩,
  ⟨⟨4544, by decide⟩, [9595, 5142, 9599], [true, true, true]⟩,
  ⟨⟨4545, by decide⟩, [9594, 5039, 9602], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part175
