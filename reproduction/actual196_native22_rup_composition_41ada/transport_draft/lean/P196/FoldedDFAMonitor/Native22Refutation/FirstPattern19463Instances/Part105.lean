import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23059, 23060, 23061, 23062, 23063, 23070, 23071, 23072.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part105
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3596, by decide⟩, [7937, 5258, 7940], [true, true, true]⟩,
  ⟨⟨3597, by decide⟩, [7938, 5259, 7940], [true, true, true]⟩,
  ⟨⟨3598, by decide⟩, [7934, 5019, 7942], [true, true, true]⟩,
  ⟨⟨3599, by decide⟩, [7937, 5039, 7942], [true, true, true]⟩,
  ⟨⟨3600, by decide⟩, [7938, 5040, 7942], [true, true, true]⟩,
  ⟨⟨3607, by decide⟩, [7953, 5783, 7954], [true, true, true]⟩,
  ⟨⟨3608, by decide⟩, [7951, 6035, 7955], [true, true, true]⟩,
  ⟨⟨3609, by decide⟩, [7952, 5141, 7956], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part105
