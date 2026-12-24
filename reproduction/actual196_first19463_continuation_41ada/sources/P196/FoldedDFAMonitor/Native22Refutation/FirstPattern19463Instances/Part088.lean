import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22865, 22866, 22867, 22868, 22870, 22871, 22873, 22874.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part088
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3402, by decide⟩, [5180, 5258, 7550], [true, true, true]⟩,
  ⟨⟨3403, by decide⟩, [5181, 5259, 7550], [true, true, true]⟩,
  ⟨⟨3404, by decide⟩, [5180, 5039, 7552], [true, true, true]⟩,
  ⟨⟨3405, by decide⟩, [5181, 5040, 7552], [true, true, true]⟩,
  ⟨⟨3407, by decide⟩, [7569, 5141, 7571], [true, true, true]⟩,
  ⟨⟨3408, by decide⟩, [7570, 5142, 7571], [true, true, true]⟩,
  ⟨⟨3410, by decide⟩, [7566, 5782, 7585], [true, true, true]⟩,
  ⟨⟨3411, by decide⟩, [7567, 5783, 7585], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part088
