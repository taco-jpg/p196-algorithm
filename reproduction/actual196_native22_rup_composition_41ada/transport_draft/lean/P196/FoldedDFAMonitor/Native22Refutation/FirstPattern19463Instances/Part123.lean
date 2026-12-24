import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23330, 23331, 23333, 23335, 23336, 23338, 23339, 23342.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part123
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3867, by decide⟩, [8409, 5141, 8411], [true, true, true]⟩,
  ⟨⟨3868, by decide⟩, [8410, 5142, 8411], [true, true, true]⟩,
  ⟨⟨3870, by decide⟩, [8413, 5141, 8414], [true, true, true]⟩,
  ⟨⟨3872, by decide⟩, [8417, 5039, 8419], [true, true, true]⟩,
  ⟨⟨3873, by decide⟩, [8418, 5040, 8419], [true, true, true]⟩,
  ⟨⟨3875, by decide⟩, [8421, 5141, 8423], [true, true, true]⟩,
  ⟨⟨3876, by decide⟩, [8422, 5142, 8423], [true, true, true]⟩,
  ⟨⟨3879, by decide⟩, [8426, 5782, 8428], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part123
