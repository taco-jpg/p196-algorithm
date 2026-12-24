import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24125, 24126, 24127, 24128, 24129, 24130, 24132, 24133.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part188
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4662, by decide⟩, [9871, 5906, 9874], [true, true, true]⟩,
  ⟨⟨4663, by decide⟩, [9870, 5141, 9875], [true, true, true]⟩,
  ⟨⟨4664, by decide⟩, [9871, 5142, 9875], [true, true, true]⟩,
  ⟨⟨4665, by decide⟩, [9871, 5259, 9876], [true, true, true]⟩,
  ⟨⟨4666, by decide⟩, [9870, 5039, 9878], [true, true, true]⟩,
  ⟨⟨4667, by decide⟩, [9871, 5040, 9878], [true, true, true]⟩,
  ⟨⟨4669, by decide⟩, [9880, 5141, 9882], [true, true, true]⟩,
  ⟨⟨4670, by decide⟩, [9881, 5142, 9882], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part188
