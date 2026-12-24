import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22357, 22358, 22359, 22362, 22363, 22364, 22365, 22367.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part040
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2894, by decide⟩, [6707, 5142, 6710], [true, true, true]⟩,
  ⟨⟨2895, by decide⟩, [6706, 5039, 6713], [true, true, true]⟩,
  ⟨⟨2896, by decide⟩, [6707, 5040, 6713], [true, true, true]⟩,
  ⟨⟨2899, by decide⟩, [6718, 5906, 6719], [true, true, true]⟩,
  ⟨⟨2900, by decide⟩, [6714, 5019, 6720], [true, true, true]⟩,
  ⟨⟨2901, by decide⟩, [6717, 5039, 6720], [true, true, true]⟩,
  ⟨⟨2902, by decide⟩, [6718, 5040, 6720], [true, true, true]⟩,
  ⟨⟨2904, by decide⟩, [6722, 5141, 6724], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part040
