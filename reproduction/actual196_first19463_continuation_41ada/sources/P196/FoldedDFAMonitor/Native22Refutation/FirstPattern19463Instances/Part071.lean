import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22639, 22640, 22644, 22645, 22646, 22647, 22648, 22649.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part071
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3176, by decide⟩, [7217, 5040, 7226], [true, true, true]⟩,
  ⟨⟨3177, by decide⟩, [1292, 7237, 5081], [true, false, false]⟩,
  ⟨⟨3181, by decide⟩, [7240, 5019, 7244], [true, true, true]⟩,
  ⟨⟨3182, by decide⟩, [7242, 5039, 7244], [true, true, true]⟩,
  ⟨⟨3183, by decide⟩, [7243, 5040, 7244], [true, true, true]⟩,
  ⟨⟨3184, by decide⟩, [1453, 7245, 5081], [true, false, false]⟩,
  ⟨⟨3185, by decide⟩, [1473, 7247, 5081], [true, false, false]⟩,
  ⟨⟨3186, by decide⟩, [1474, 7248, 5081], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part071
