import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23007, 23008, 23009, 23010, 23013, 23014, 23016, 23017.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part102
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3544, by decide⟩, [7863, 5141, 7866], [true, true, true]⟩,
  ⟨⟨3545, by decide⟩, [7864, 5142, 7866], [true, true, true]⟩,
  ⟨⟨3546, by decide⟩, [7857, 5019, 7869], [true, true, true]⟩,
  ⟨⟨3547, by decide⟩, [7870, 5783, 7871], [true, true, true]⟩,
  ⟨⟨3550, by decide⟩, [7876, 5141, 7878], [true, true, true]⟩,
  ⟨⟨3551, by decide⟩, [7877, 5142, 7878], [true, true, true]⟩,
  ⟨⟨3553, by decide⟩, [7879, 5019, 7883], [true, true, true]⟩,
  ⟨⟨3554, by decide⟩, [7881, 5039, 7883], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part102
