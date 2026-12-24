import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22676, 22677, 22678, 22679, 22680, 22681, 22682, 22683.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part075
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3213, by decide⟩, [7284, 5906, 7288], [true, true, true]⟩,
  ⟨⟨3214, by decide⟩, [7274, 5604, 7289], [true, true, true]⟩,
  ⟨⟨3215, by decide⟩, [7283, 5621, 7289], [true, true, true]⟩,
  ⟨⟨3216, by decide⟩, [7284, 5622, 7289], [true, true, true]⟩,
  ⟨⟨3217, by decide⟩, [7283, 5141, 7290], [true, true, true]⟩,
  ⟨⟨3218, by decide⟩, [7284, 5142, 7290], [true, true, true]⟩,
  ⟨⟨3219, by decide⟩, [7272, 5019, 7293], [true, true, true]⟩,
  ⟨⟨3220, by decide⟩, [7283, 5039, 7293], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part075
