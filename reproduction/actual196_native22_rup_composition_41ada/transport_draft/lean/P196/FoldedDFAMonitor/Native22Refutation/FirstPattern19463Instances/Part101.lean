import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22990, 22991, 22994, 22995, 22996, 22997, 22999, 23001.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part101
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3527, by decide⟩, [7839, 5039, 7841], [true, true, true]⟩,
  ⟨⟨3528, by decide⟩, [7840, 5040, 7841], [true, true, true]⟩,
  ⟨⟨3531, by decide⟩, [7844, 5782, 7846], [true, true, true]⟩,
  ⟨⟨3532, by decide⟩, [7845, 5783, 7846], [true, true, true]⟩,
  ⟨⟨3533, by decide⟩, [7844, 5039, 7849], [true, true, true]⟩,
  ⟨⟨3534, by decide⟩, [7845, 5040, 7849], [true, true, true]⟩,
  ⟨⟨3536, by decide⟩, [7850, 5808, 7852], [true, true, true]⟩,
  ⟨⟨3538, by decide⟩, [7855, 5141, 7856], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part101
