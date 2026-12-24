import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27270, 27271, 27272, 27273, 27274, 27275, 27276, 27277.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part202
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨7807, by decide⟩, [1602, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7808, by decide⟩, [1624, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7809, by decide⟩, [1646, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7810, by decide⟩, [1668, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7811, by decide⟩, [1712, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7812, by decide⟩, [1734, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7813, by decide⟩, [1756, 10217, 10228], [true, true, true]⟩,
  ⟨⟨7814, by decide⟩, [10227, 3560, 10228], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part202
