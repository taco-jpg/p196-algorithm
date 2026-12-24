import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23774, 23775, 23776, 23777, 23778, 23779, 23780, 23782.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part157
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4311, by decide⟩, [9169, 5782, 9172], [true, true, true]⟩,
  ⟨⟨4312, by decide⟩, [9170, 5783, 9172], [true, true, true]⟩,
  ⟨⟨4313, by decide⟩, [9170, 5906, 9173], [true, true, true]⟩,
  ⟨⟨4314, by decide⟩, [9169, 5141, 9174], [true, true, true]⟩,
  ⟨⟨4315, by decide⟩, [9170, 5142, 9174], [true, true, true]⟩,
  ⟨⟨4316, by decide⟩, [9169, 5039, 9177], [true, true, true]⟩,
  ⟨⟨4317, by decide⟩, [9170, 5040, 9177], [true, true, true]⟩,
  ⟨⟨4319, by decide⟩, [9178, 5019, 9182], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part157
