import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22545, 22546, 22548, 22549, 22553, 22554, 22555, 22556.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part060
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3082, by decide⟩, [7063, 5039, 7066], [true, true, true]⟩,
  ⟨⟨3083, by decide⟩, [7064, 5040, 7066], [true, true, true]⟩,
  ⟨⟨3085, by decide⟩, [7068, 5039, 7070], [true, true, true]⟩,
  ⟨⟨3086, by decide⟩, [7069, 5040, 7070], [true, true, true]⟩,
  ⟨⟨3090, by decide⟩, [1563, 7094, 5047], [true, false, false]⟩,
  ⟨⟨3091, by decide⟩, [1583, 7101, 5047], [true, false, false]⟩,
  ⟨⟨3092, by decide⟩, [1584, 7102, 5047], [true, false, false]⟩,
  ⟨⟨3093, by decide⟩, [7102, 5828, 7104], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part060
