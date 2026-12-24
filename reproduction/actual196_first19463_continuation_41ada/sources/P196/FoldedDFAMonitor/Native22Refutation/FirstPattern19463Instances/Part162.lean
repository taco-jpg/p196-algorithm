import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23829, 23830, 23831, 23832, 23833, 23834, 23835, 23836.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part162
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4366, by decide⟩, [9296, 5905, 9298], [true, true, true]⟩,
  ⟨⟨4367, by decide⟩, [9297, 5906, 9298], [true, true, true]⟩,
  ⟨⟨4368, by decide⟩, [9296, 5621, 9299], [true, true, true]⟩,
  ⟨⟨4369, by decide⟩, [9296, 5141, 9300], [true, true, true]⟩,
  ⟨⟨4370, by decide⟩, [9297, 5142, 9300], [true, true, true]⟩,
  ⟨⟨4371, by decide⟩, [9296, 5258, 9301], [true, true, true]⟩,
  ⟨⟨4372, by decide⟩, [9297, 5259, 9301], [true, true, true]⟩,
  ⟨⟨4373, by decide⟩, [9296, 5039, 9303], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part162
