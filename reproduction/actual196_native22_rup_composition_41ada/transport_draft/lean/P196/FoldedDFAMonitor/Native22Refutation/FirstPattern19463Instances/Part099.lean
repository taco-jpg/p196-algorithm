import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22959, 22961, 22966, 22968, 22974, 22975, 22976, 22977.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part099
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3496, by decide⟩, [7792, 5142, 7793], [true, true, true]⟩,
  ⟨⟨3498, by decide⟩, [7795, 5142, 7796], [true, true, true]⟩,
  ⟨⟨3503, by decide⟩, [7803, 5142, 7804], [true, true, true]⟩,
  ⟨⟨3505, by decide⟩, [7806, 5039, 7807], [true, true, true]⟩,
  ⟨⟨3511, by decide⟩, [7821, 5782, 7823], [true, true, true]⟩,
  ⟨⟨3512, by decide⟩, [7822, 5906, 7824], [true, true, true]⟩,
  ⟨⟨3513, by decide⟩, [7821, 5141, 7825], [true, true, true]⟩,
  ⟨⟨3514, by decide⟩, [7822, 5142, 7825], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part099
