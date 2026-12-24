import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23313, 23314, 23315, 23318, 23324, 23325, 23326, 23327.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part122
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3850, by decide⟩, [5360, 5259, 8364], [true, true, true]⟩,
  ⟨⟨3851, by decide⟩, [5359, 5039, 8366], [true, true, true]⟩,
  ⟨⟨3852, by decide⟩, [5360, 5040, 8366], [true, true, true]⟩,
  ⟨⟨3855, by decide⟩, [8390, 5019, 8392], [true, true, true]⟩,
  ⟨⟨3861, by decide⟩, [8400, 5905, 8403], [true, true, true]⟩,
  ⟨⟨3862, by decide⟩, [8395, 5019, 8404], [true, true, true]⟩,
  ⟨⟨3863, by decide⟩, [8400, 5039, 8404], [true, true, true]⟩,
  ⟨⟨3864, by decide⟩, [8401, 5040, 8404], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part122
