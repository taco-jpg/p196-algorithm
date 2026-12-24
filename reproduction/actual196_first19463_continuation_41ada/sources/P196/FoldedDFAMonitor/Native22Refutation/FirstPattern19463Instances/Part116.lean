import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23171, 23174, 23175, 23189, 23191, 23192, 23193, 23194.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part116
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3708, by decide⟩, [8153, 5040, 8157], [true, true, true]⟩,
  ⟨⟨3711, by decide⟩, [8159, 5141, 8161], [true, true, true]⟩,
  ⟨⟨3712, by decide⟩, [8160, 5142, 8161], [true, true, true]⟩,
  ⟨⟨3726, by decide⟩, [8176, 5142, 8177], [true, true, true]⟩,
  ⟨⟨3728, by decide⟩, [5460, 5905, 8180], [true, true, true]⟩,
  ⟨⟨3729, by decide⟩, [5461, 5906, 8180], [true, true, true]⟩,
  ⟨⟨3730, by decide⟩, [5447, 5604, 8181], [true, true, true]⟩,
  ⟨⟨3731, by decide⟩, [5460, 5621, 8181], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part116
