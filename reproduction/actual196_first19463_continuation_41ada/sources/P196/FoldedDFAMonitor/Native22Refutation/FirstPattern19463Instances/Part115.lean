import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23157, 23158, 23160, 23166, 23167, 23168, 23169, 23170.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part115
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3694, by decide⟩, [8137, 5039, 8140], [true, true, true]⟩,
  ⟨⟨3695, by decide⟩, [8138, 5040, 8140], [true, true, true]⟩,
  ⟨⟨3697, by decide⟩, [8141, 5604, 8145], [true, true, true]⟩,
  ⟨⟨3703, by decide⟩, [8150, 5778, 8155], [true, true, true]⟩,
  ⟨⟨3704, by decide⟩, [8152, 5782, 8155], [true, true, true]⟩,
  ⟨⟨3705, by decide⟩, [8153, 5783, 8155], [true, true, true]⟩,
  ⟨⟨3706, by decide⟩, [8150, 5254, 8156], [true, true, true]⟩,
  ⟨⟨3707, by decide⟩, [8147, 5019, 8157], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part115
