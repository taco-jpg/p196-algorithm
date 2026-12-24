import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22445, 22446, 22447, 22448, 22449, 22450, 22451, 22452.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part048
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2982, by decide⟩, [6865, 6035, 6869], [true, true, true]⟩,
  ⟨⟨2983, by decide⟩, [6860, 5019, 6873], [true, true, true]⟩,
  ⟨⟨2984, by decide⟩, [6867, 5039, 6873], [true, true, true]⟩,
  ⟨⟨2985, by decide⟩, [1211, 6874, 4961], [true, false, false]⟩,
  ⟨⟨2986, by decide⟩, [1231, 6881, 4961], [true, false, false]⟩,
  ⟨⟨2987, by decide⟩, [1232, 6882, 4961], [true, false, false]⟩,
  ⟨⟨2988, by decide⟩, [6881, 5782, 6884], [true, true, true]⟩,
  ⟨⟨2989, by decide⟩, [6881, 5141, 6886], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part048
