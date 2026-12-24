import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22942, 22943, 22944, 22945, 22946, 22947, 22948, 22949.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part097
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3479, by decide⟩, [1936, 7761, 5301], [true, false, false]⟩,
  ⟨⟨3480, by decide⟩, [7761, 5828, 7763], [true, true, true]⟩,
  ⟨⟨3481, by decide⟩, [7760, 5905, 7764], [true, true, true]⟩,
  ⟨⟨3482, by decide⟩, [7761, 5906, 7764], [true, true, true]⟩,
  ⟨⟨3483, by decide⟩, [7760, 5621, 7765], [true, true, true]⟩,
  ⟨⟨3484, by decide⟩, [7761, 5622, 7765], [true, true, true]⟩,
  ⟨⟨3485, by decide⟩, [7760, 5141, 7766], [true, true, true]⟩,
  ⟨⟨3486, by decide⟩, [7761, 5142, 7766], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part097
