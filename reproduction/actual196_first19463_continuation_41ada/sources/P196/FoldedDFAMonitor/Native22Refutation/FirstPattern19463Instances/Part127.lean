import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23389, 23391, 23392, 23393, 23394, 23395, 23396, 23397.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part127
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3926, by decide⟩, [8531, 5141, 8532], [true, true, true]⟩,
  ⟨⟨3928, by decide⟩, [8534, 5040, 8535], [true, true, true]⟩,
  ⟨⟨3929, by decide⟩, [2424, 8543, 5496], [true, false, false]⟩,
  ⟨⟨3930, by decide⟩, [2426, 8544, 5496], [true, false, false]⟩,
  ⟨⟨3931, by decide⟩, [2433, 8547, 5496], [true, false, false]⟩,
  ⟨⟨3932, by decide⟩, [2441, 8552, 5496], [true, false, false]⟩,
  ⟨⟨3933, by decide⟩, [2442, 8553, 5496], [true, false, false]⟩,
  ⟨⟨3934, by decide⟩, [8552, 5039, 8558], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part127
