import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22775, 22776, 22777, 22778, 22792, 22793, 22794, 22795.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part082
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3312, by decide⟩, [7459, 5622, 7463], [true, true, true]⟩,
  ⟨⟨3313, by decide⟩, [7459, 5142, 7464], [true, true, true]⟩,
  ⟨⟨3314, by decide⟩, [7452, 5019, 7467], [true, true, true]⟩,
  ⟨⟨3315, by decide⟩, [7459, 5040, 7467], [true, true, true]⟩,
  ⟨⟨3329, by decide⟩, [7478, 5783, 7480], [true, true, true]⟩,
  ⟨⟨3330, by decide⟩, [7470, 5019, 7485], [true, true, true]⟩,
  ⟨⟨3331, by decide⟩, [7477, 5039, 7485], [true, true, true]⟩,
  ⟨⟨3332, by decide⟩, [7478, 5040, 7485], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part082
