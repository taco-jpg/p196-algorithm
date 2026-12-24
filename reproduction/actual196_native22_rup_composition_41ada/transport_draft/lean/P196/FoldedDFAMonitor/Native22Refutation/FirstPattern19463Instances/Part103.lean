import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23018, 23020, 23022, 23038, 23039, 23040, 23041, 23043.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part103
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3555, by decide⟩, [7882, 5040, 7883], [true, true, true]⟩,
  ⟨⟨3557, by decide⟩, [7885, 5039, 7886], [true, true, true]⟩,
  ⟨⟨3559, by decide⟩, [7887, 5019, 7889], [true, true, true]⟩,
  ⟨⟨3575, by decide⟩, [7904, 5905, 7907], [true, true, true]⟩,
  ⟨⟨3576, by decide⟩, [7904, 5141, 7908], [true, true, true]⟩,
  ⟨⟨3577, by decide⟩, [7904, 5039, 7911], [true, true, true]⟩,
  ⟨⟨3578, by decide⟩, [7905, 5040, 7911], [true, true, true]⟩,
  ⟨⟨3580, by decide⟩, [7912, 5019, 7916], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part103
