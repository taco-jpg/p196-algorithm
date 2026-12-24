import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22502, 22503, 22504, 22505, 22506, 22507, 22508, 22509.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part055
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3039, by decide⟩, [1100, 6982, 4961], [true, false, false]⟩,
  ⟨⟨3040, by decide⟩, [6981, 5905, 6984], [true, true, true]⟩,
  ⟨⟨3041, by decide⟩, [6982, 5906, 6984], [true, true, true]⟩,
  ⟨⟨3042, by decide⟩, [6981, 5141, 6985], [true, true, true]⟩,
  ⟨⟨3043, by decide⟩, [6982, 5142, 6985], [true, true, true]⟩,
  ⟨⟨3044, by decide⟩, [6974, 5019, 6988], [true, true, true]⟩,
  ⟨⟨3045, by decide⟩, [6981, 5039, 6988], [true, true, true]⟩,
  ⟨⟨3046, by decide⟩, [6982, 5040, 6988], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part055
