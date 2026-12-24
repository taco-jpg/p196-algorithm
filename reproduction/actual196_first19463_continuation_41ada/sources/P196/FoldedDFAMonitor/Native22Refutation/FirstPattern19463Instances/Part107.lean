import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23087, 23089, 23090, 23091, 23092, 23093, 23094, 23095.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part107
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3624, by decide⟩, [7970, 5019, 7996], [true, true, true]⟩,
  ⟨⟨3626, by decide⟩, [506, 8010, 5363], [true, false, false]⟩,
  ⟨⟨3627, by decide⟩, [526, 8017, 5363], [true, false, false]⟩,
  ⟨⟨3628, by decide⟩, [527, 8018, 5363], [true, false, false]⟩,
  ⟨⟨3629, by decide⟩, [8018, 5142, 8021], [true, true, true]⟩,
  ⟨⟨3630, by decide⟩, [8010, 5019, 8024], [true, true, true]⟩,
  ⟨⟨3631, by decide⟩, [8017, 5039, 8024], [true, true, true]⟩,
  ⟨⟨3632, by decide⟩, [8018, 5040, 8024], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part107
