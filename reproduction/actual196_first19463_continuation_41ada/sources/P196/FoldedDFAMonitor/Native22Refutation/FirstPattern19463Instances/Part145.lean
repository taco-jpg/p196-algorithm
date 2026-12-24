import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23651, 23652, 23653, 23655, 23656, 23657, 23659, 23660.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part145
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4188, by decide⟩, [8935, 5142, 8937], [true, true, true]⟩,
  ⟨⟨4189, by decide⟩, [8934, 5039, 8940], [true, true, true]⟩,
  ⟨⟨4190, by decide⟩, [8935, 5040, 8940], [true, true, true]⟩,
  ⟨⟨4192, by decide⟩, [8941, 5019, 8945], [true, true, true]⟩,
  ⟨⟨4193, by decide⟩, [8943, 5039, 8945], [true, true, true]⟩,
  ⟨⟨4194, by decide⟩, [8944, 5040, 8945], [true, true, true]⟩,
  ⟨⟨4196, by decide⟩, [8947, 5141, 8949], [true, true, true]⟩,
  ⟨⟨4197, by decide⟩, [8948, 5142, 8949], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part145
