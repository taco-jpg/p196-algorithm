import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24067, 24068, 24069, 24070, 24071, 24072, 24074, 24075.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part182
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4604, by decide⟩, [2728, 9717, 5720], [true, false, false]⟩,
  ⟨⟨4605, by decide⟩, [9716, 5905, 9719], [true, true, true]⟩,
  ⟨⟨4606, by decide⟩, [9716, 5141, 9720], [true, true, true]⟩,
  ⟨⟨4607, by decide⟩, [9717, 5142, 9720], [true, true, true]⟩,
  ⟨⟨4608, by decide⟩, [9716, 5039, 9723], [true, true, true]⟩,
  ⟨⟨4609, by decide⟩, [9717, 5040, 9723], [true, true, true]⟩,
  ⟨⟨4611, by decide⟩, [9725, 5141, 9727], [true, true, true]⟩,
  ⟨⟨4612, by decide⟩, [9726, 5142, 9727], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part182
