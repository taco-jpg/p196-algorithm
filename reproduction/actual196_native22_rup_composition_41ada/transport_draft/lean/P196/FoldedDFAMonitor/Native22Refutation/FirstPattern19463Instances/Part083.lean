import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22802, 22803, 22805, 22806, 22807, 22808, 22809, 22810.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part083
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3339, by decide⟩, [7492, 6035, 7495], [true, true, true]⟩,
  ⟨⟨3340, by decide⟩, [7486, 5019, 7500], [true, true, true]⟩,
  ⟨⟨3342, by decide⟩, [5202, 5782, 7504], [true, true, true]⟩,
  ⟨⟨3343, by decide⟩, [5203, 5783, 7504], [true, true, true]⟩,
  ⟨⟨3344, by decide⟩, [5201, 5904, 7505], [true, true, true]⟩,
  ⟨⟨3345, by decide⟩, [5202, 5905, 7505], [true, true, true]⟩,
  ⟨⟨3346, by decide⟩, [5203, 5906, 7505], [true, true, true]⟩,
  ⟨⟨3347, by decide⟩, [5202, 5621, 7506], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part083
