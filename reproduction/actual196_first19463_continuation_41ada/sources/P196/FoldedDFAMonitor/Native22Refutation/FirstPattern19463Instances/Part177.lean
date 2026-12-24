import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24025, 24026, 24027, 24028, 24029, 24031, 24032, 24033.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part177
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4562, by decide⟩, [2697, 9648, 5720], [true, false, false]⟩,
  ⟨⟨4563, by decide⟩, [2705, 9652, 5720], [true, false, false]⟩,
  ⟨⟨4564, by decide⟩, [2706, 9653, 5720], [true, false, false]⟩,
  ⟨⟨4565, by decide⟩, [9652, 5039, 9657], [true, true, true]⟩,
  ⟨⟨4566, by decide⟩, [9653, 5040, 9657], [true, true, true]⟩,
  ⟨⟨4568, by decide⟩, [9659, 5142, 9660], [true, true, true]⟩,
  ⟨⟨4569, by decide⟩, [9661, 5039, 9662], [true, true, true]⟩,
  ⟨⟨4570, by decide⟩, [5737, 5905, 9668], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part177
