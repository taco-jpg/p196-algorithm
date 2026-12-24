import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22735, 22736, 22737, 22742, 22743, 22744, 22747, 22748.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part080
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3272, by decide⟩, [7393, 5019, 7410], [true, true, true]⟩,
  ⟨⟨3273, by decide⟩, [7401, 5039, 7410], [true, true, true]⟩,
  ⟨⟨3274, by decide⟩, [7402, 5040, 7410], [true, true, true]⟩,
  ⟨⟨3279, by decide⟩, [7411, 5019, 7421], [true, true, true]⟩,
  ⟨⟨3280, by decide⟩, [7416, 5039, 7421], [true, true, true]⟩,
  ⟨⟨3281, by decide⟩, [7417, 5040, 7421], [true, true, true]⟩,
  ⟨⟨3284, by decide⟩, [7426, 5259, 7428], [true, true, true]⟩,
  ⟨⟨3285, by decide⟩, [7422, 5019, 7429], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part080
