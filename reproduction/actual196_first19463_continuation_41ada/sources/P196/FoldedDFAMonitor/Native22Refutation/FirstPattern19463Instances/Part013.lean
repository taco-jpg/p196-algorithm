import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22045, 22047, 22048, 22049, 22051, 22053, 22054, 22055.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part013
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2582, by decide⟩, [6110, 5040, 6116], [true, true, true]⟩,
  ⟨⟨2584, by decide⟩, [6117, 5019, 6121], [true, true, true]⟩,
  ⟨⟨2585, by decide⟩, [6119, 5039, 6121], [true, true, true]⟩,
  ⟨⟨2586, by decide⟩, [6120, 5040, 6121], [true, true, true]⟩,
  ⟨⟨2588, by decide⟩, [6123, 5142, 6124], [true, true, true]⟩,
  ⟨⟨2590, by decide⟩, [6126, 5039, 6128], [true, true, true]⟩,
  ⟨⟨2591, by decide⟩, [6127, 5040, 6128], [true, true, true]⟩,
  ⟨⟨2592, by decide⟩, [3370, 6137, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part013
