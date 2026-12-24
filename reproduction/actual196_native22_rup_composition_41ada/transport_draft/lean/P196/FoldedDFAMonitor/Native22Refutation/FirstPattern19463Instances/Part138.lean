import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23578, 23580, 23583, 23587, 23588, 23589, 23594, 23595.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part138
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4115, by decide⟩, [8793, 5142, 8794], [true, true, true]⟩,
  ⟨⟨4117, by decide⟩, [8796, 5040, 8797], [true, true, true]⟩,
  ⟨⟨4120, by decide⟩, [8805, 5905, 8807], [true, true, true]⟩,
  ⟨⟨4124, by decide⟩, [8808, 5019, 8814], [true, true, true]⟩,
  ⟨⟨4125, by decide⟩, [8811, 5039, 8814], [true, true, true]⟩,
  ⟨⟨4126, by decide⟩, [8812, 5040, 8814], [true, true, true]⟩,
  ⟨⟨4131, by decide⟩, [8816, 5141, 8818], [true, true, true]⟩,
  ⟨⟨4132, by decide⟩, [8817, 5142, 8818], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part138
