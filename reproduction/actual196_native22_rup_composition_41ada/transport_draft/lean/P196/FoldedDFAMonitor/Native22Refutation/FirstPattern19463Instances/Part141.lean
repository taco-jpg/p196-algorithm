import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23613, 23614, 23616, 23617, 23618, 23620, 23621, 23623.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part141
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4150, by decide⟩, [8859, 5039, 8866], [true, true, true]⟩,
  ⟨⟨4151, by decide⟩, [8860, 5040, 8866], [true, true, true]⟩,
  ⟨⟨4153, by decide⟩, [8867, 5019, 8871], [true, true, true]⟩,
  ⟨⟨4154, by decide⟩, [8869, 5039, 8871], [true, true, true]⟩,
  ⟨⟨4155, by decide⟩, [8870, 5040, 8871], [true, true, true]⟩,
  ⟨⟨4157, by decide⟩, [8873, 5141, 8875], [true, true, true]⟩,
  ⟨⟨4158, by decide⟩, [8874, 5142, 8875], [true, true, true]⟩,
  ⟨⟨4160, by decide⟩, [8877, 5039, 8879], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part141
