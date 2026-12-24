import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22413, 22414, 22415, 22416, 22417, 22418, 22419, 22420.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part044
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2950, by decide⟩, [6798, 5019, 6802], [true, true, true]⟩,
  ⟨⟨2951, by decide⟩, [6800, 5039, 6802], [true, true, true]⟩,
  ⟨⟨2952, by decide⟩, [967, 6818, 4961], [true, false, false]⟩,
  ⟨⟨2953, by decide⟩, [968, 6819, 4961], [true, false, false]⟩,
  ⟨⟨2954, by decide⟩, [6818, 5039, 6823], [true, true, true]⟩,
  ⟨⟨2955, by decide⟩, [6819, 5040, 6823], [true, true, true]⟩,
  ⟨⟨2956, by decide⟩, [1145, 6824, 4961], [true, false, false]⟩,
  ⟨⟨2957, by decide⟩, [1165, 6831, 4961], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part044
