import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23355, 23356, 23368, 23374, 23375, 23376, 23377, 23378.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part125
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3892, by decide⟩, [8451, 5039, 8454], [true, true, true]⟩,
  ⟨⟨3893, by decide⟩, [8452, 5040, 8454], [true, true, true]⟩,
  ⟨⟨3905, by decide⟩, [8489, 5141, 8490], [true, true, true]⟩,
  ⟨⟨3911, by decide⟩, [8498, 5141, 8500], [true, true, true]⟩,
  ⟨⟨3912, by decide⟩, [8383, 5782, 8502], [true, true, true]⟩,
  ⟨⟨3913, by decide⟩, [8383, 5905, 8503], [true, true, true]⟩,
  ⟨⟨3914, by decide⟩, [8383, 5141, 8504], [true, true, true]⟩,
  ⟨⟨3915, by decide⟩, [8384, 5142, 8504], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part125
