import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22597, 22598, 22599, 22600, 22601, 22602, 22603, 22604.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part066
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3134, by decide⟩, [7166, 5039, 7174], [true, true, true]⟩,
  ⟨⟨3135, by decide⟩, [7167, 5040, 7174], [true, true, true]⟩,
  ⟨⟨3136, by decide⟩, [1607, 7175, 5047], [true, false, false]⟩,
  ⟨⟨3137, by decide⟩, [1624, 7182, 5047], [true, false, false]⟩,
  ⟨⟨3138, by decide⟩, [1627, 7184, 5047], [true, false, false]⟩,
  ⟨⟨3139, by decide⟩, [1628, 7185, 5047], [true, false, false]⟩,
  ⟨⟨3140, by decide⟩, [7184, 5782, 7187], [true, true, true]⟩,
  ⟨⟨3141, by decide⟩, [7185, 5783, 7187], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part066
