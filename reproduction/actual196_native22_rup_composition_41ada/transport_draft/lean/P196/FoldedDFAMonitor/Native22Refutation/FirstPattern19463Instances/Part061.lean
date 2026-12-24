import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22557, 22558, 22559, 22560, 22561, 22562, 22563, 22564.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part061
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3094, by decide⟩, [7102, 5622, 7106], [true, true, true]⟩,
  ⟨⟨3095, by decide⟩, [7101, 5141, 7107], [true, true, true]⟩,
  ⟨⟨3096, by decide⟩, [7102, 5142, 7107], [true, true, true]⟩,
  ⟨⟨3097, by decide⟩, [7094, 5019, 7110], [true, true, true]⟩,
  ⟨⟨3098, by decide⟩, [7101, 5039, 7110], [true, true, true]⟩,
  ⟨⟨3099, by decide⟩, [7102, 5040, 7110], [true, true, true]⟩,
  ⟨⟨3100, by decide⟩, [1761, 7111, 5047], [true, false, false]⟩,
  ⟨⟨3101, by decide⟩, [1781, 7118, 5047], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part061
