import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23708, 23709, 23710, 23711, 23712, 23713, 23714, 23716.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part150
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4245, by decide⟩, [3901, 9049, 5641], [true, false, false]⟩,
  ⟨⟨4246, by decide⟩, [9048, 5141, 9051], [true, true, true]⟩,
  ⟨⟨4247, by decide⟩, [9049, 5142, 9051], [true, true, true]⟩,
  ⟨⟨4248, by decide⟩, [9049, 5259, 9052], [true, true, true]⟩,
  ⟨⟨4249, by decide⟩, [9049, 4934, 9053], [true, true, true]⟩,
  ⟨⟨4250, by decide⟩, [9048, 5039, 9054], [true, true, true]⟩,
  ⟨⟨4251, by decide⟩, [9049, 5040, 9054], [true, true, true]⟩,
  ⟨⟨4253, by decide⟩, [9055, 5019, 9059], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part150
