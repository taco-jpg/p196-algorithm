import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23120, 23121, 23122, 23123, 23124, 23125, 23126, 23127.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part111
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3657, by decide⟩, [8092, 5039, 8097], [true, true, true]⟩,
  ⟨⟨3658, by decide⟩, [8093, 5040, 8097], [true, true, true]⟩,
  ⟨⟨3659, by decide⟩, [638, 8098, 5363], [true, false, false]⟩,
  ⟨⟨3660, by decide⟩, [658, 8105, 5363], [true, false, false]⟩,
  ⟨⟨3661, by decide⟩, [659, 8106, 5363], [true, false, false]⟩,
  ⟨⟨3662, by decide⟩, [8105, 5782, 8108], [true, true, true]⟩,
  ⟨⟨3663, by decide⟩, [8106, 5783, 8108], [true, true, true]⟩,
  ⟨⟨3664, by decide⟩, [8105, 5905, 8109], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part111
