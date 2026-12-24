import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23740, 23741, 23742, 23743, 23744, 23745, 23746, 23747.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part153
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4277, by decide⟩, [9102, 5142, 9103], [true, true, true]⟩,
  ⟨⟨4278, by decide⟩, [5662, 5782, 9109], [true, true, true]⟩,
  ⟨⟨4279, by decide⟩, [5663, 5783, 9109], [true, true, true]⟩,
  ⟨⟨4280, by decide⟩, [5662, 5905, 9110], [true, true, true]⟩,
  ⟨⟨4281, by decide⟩, [5663, 5906, 9110], [true, true, true]⟩,
  ⟨⟨4282, by decide⟩, [5648, 5604, 9111], [true, true, true]⟩,
  ⟨⟨4283, by decide⟩, [5662, 5621, 9111], [true, true, true]⟩,
  ⟨⟨4284, by decide⟩, [5663, 5622, 9111], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part153
