import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22518, 22519, 22520, 22521, 22522, 22523, 22524, 22525.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part057
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3055, by decide⟩, [7003, 5039, 7009], [true, true, true]⟩,
  ⟨⟨3056, by decide⟩, [7004, 5040, 7009], [true, true, true]⟩,
  ⟨⟨3057, by decide⟩, [3326, 7011, 4950], [true, false, false]⟩,
  ⟨⟨3058, by decide⟩, [3335, 7016, 4950], [true, false, false]⟩,
  ⟨⟨3059, by decide⟩, [3343, 7021, 4950], [true, false, false]⟩,
  ⟨⟨3060, by decide⟩, [3344, 7022, 4950], [true, false, false]⟩,
  ⟨⟨3061, by decide⟩, [7021, 5141, 7025], [true, true, true]⟩,
  ⟨⟨3062, by decide⟩, [7021, 5039, 7028], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part057
