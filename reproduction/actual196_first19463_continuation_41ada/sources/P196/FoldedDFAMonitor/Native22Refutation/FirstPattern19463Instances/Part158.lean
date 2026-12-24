import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23783, 23784, 23786, 23787, 23791, 23792, 23793, 23797.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part158
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4320, by decide⟩, [9180, 5039, 9182], [true, true, true]⟩,
  ⟨⟨4321, by decide⟩, [9181, 5040, 9182], [true, true, true]⟩,
  ⟨⟨4323, by decide⟩, [9184, 5039, 9186], [true, true, true]⟩,
  ⟨⟨4324, by decide⟩, [9185, 5040, 9186], [true, true, true]⟩,
  ⟨⟨4328, by decide⟩, [9193, 5019, 9199], [true, true, true]⟩,
  ⟨⟨4329, by decide⟩, [9196, 5039, 9199], [true, true, true]⟩,
  ⟨⟨4330, by decide⟩, [9197, 5040, 9199], [true, true, true]⟩,
  ⟨⟨4334, by decide⟩, [9201, 5141, 9203], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part158
