import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23717, 23718, 23720, 23721, 23723, 23724, 23726, 23729.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part151
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4254, by decide⟩, [9057, 5039, 9059], [true, true, true]⟩,
  ⟨⟨4255, by decide⟩, [9058, 5040, 9059], [true, true, true]⟩,
  ⟨⟨4257, by decide⟩, [9061, 5141, 9063], [true, true, true]⟩,
  ⟨⟨4258, by decide⟩, [9062, 5142, 9063], [true, true, true]⟩,
  ⟨⟨4260, by decide⟩, [9065, 5039, 9067], [true, true, true]⟩,
  ⟨⟨4261, by decide⟩, [9066, 5040, 9067], [true, true, true]⟩,
  ⟨⟨4263, by decide⟩, [9073, 5141, 9074], [true, true, true]⟩,
  ⟨⟨4266, by decide⟩, [9077, 5141, 9078], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part151
