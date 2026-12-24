import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23798, 23799, 23800, 23801, 23802, 23803, 23804, 23805.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part159
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4335, by decide⟩, [9202, 5142, 9203], [true, true, true]⟩,
  ⟨⟨4336, by decide⟩, [4170, 9206, 5641], [true, false, false]⟩,
  ⟨⟨4337, by decide⟩, [4178, 9209, 5641], [true, false, false]⟩,
  ⟨⟨4338, by decide⟩, [4187, 9214, 5641], [true, false, false]⟩,
  ⟨⟨4339, by decide⟩, [4188, 9215, 5641], [true, false, false]⟩,
  ⟨⟨4340, by decide⟩, [9215, 5783, 9217], [true, true, true]⟩,
  ⟨⟨4341, by decide⟩, [9214, 5141, 9219], [true, true, true]⟩,
  ⟨⟨4342, by decide⟩, [9215, 5142, 9219], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part159
