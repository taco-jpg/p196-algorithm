import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23256, 23257, 23258, 23260, 23262, 23263, 23277, 23278.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part119
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3793, by decide⟩, [8262, 5019, 8270], [true, true, true]⟩,
  ⟨⟨3794, by decide⟩, [8266, 5039, 8270], [true, true, true]⟩,
  ⟨⟨3795, by decide⟩, [8267, 5040, 8270], [true, true, true]⟩,
  ⟨⟨3797, by decide⟩, [8272, 5142, 8273], [true, true, true]⟩,
  ⟨⟨3799, by decide⟩, [8275, 5039, 8276], [true, true, true]⟩,
  ⟨⟨3800, by decide⟩, [8278, 5142, 8279], [true, true, true]⟩,
  ⟨⟨3814, by decide⟩, [8298, 5039, 8305], [true, true, true]⟩,
  ⟨⟨3815, by decide⟩, [8299, 5040, 8305], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part119
