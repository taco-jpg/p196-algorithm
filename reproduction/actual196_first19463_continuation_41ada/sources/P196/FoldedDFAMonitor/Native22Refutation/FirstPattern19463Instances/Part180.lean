import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24050, 24051, 24052, 24053, 24055, 24056, 24057, 24058.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part180
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4587, by decide⟩, [5849, 5141, 9681], [true, true, true]⟩,
  ⟨⟨4588, by decide⟩, [5850, 5142, 9681], [true, true, true]⟩,
  ⟨⟨4589, by decide⟩, [5849, 5258, 9682], [true, true, true]⟩,
  ⟨⟨4590, by decide⟩, [5850, 5259, 9682], [true, true, true]⟩,
  ⟨⟨4592, by decide⟩, [9684, 5039, 9686], [true, true, true]⟩,
  ⟨⟨4593, by decide⟩, [9685, 5040, 9686], [true, true, true]⟩,
  ⟨⟨4594, by decide⟩, [9687, 5781, 9689], [true, true, true]⟩,
  ⟨⟨4595, by decide⟩, [9688, 5782, 9689], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part180
