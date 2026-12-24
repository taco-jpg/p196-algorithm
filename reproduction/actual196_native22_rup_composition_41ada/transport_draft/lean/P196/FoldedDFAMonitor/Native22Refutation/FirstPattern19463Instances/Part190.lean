import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24142, 24143, 24144, 24145, 24146, 24147, 24148, 24149.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part190
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4679, by decide⟩, [2992, 9930, 4907], [true, false, false]⟩,
  ⟨⟨4680, by decide⟩, [9929, 5905, 9932], [true, true, true]⟩,
  ⟨⟨4681, by decide⟩, [9929, 5141, 9933], [true, true, true]⟩,
  ⟨⟨4682, by decide⟩, [9930, 5142, 9933], [true, true, true]⟩,
  ⟨⟨4683, by decide⟩, [9929, 5039, 9936], [true, true, true]⟩,
  ⟨⟨4684, by decide⟩, [9930, 5040, 9936], [true, true, true]⟩,
  ⟨⟨4685, by decide⟩, [3014, 9941, 4907], [true, false, false]⟩,
  ⟨⟨4686, by decide⟩, [9941, 5040, 9945], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part190
