import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22320, 22321, 22322, 22323, 22324, 22325, 22326, 22328.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part037
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2857, by decide⟩, [6653, 5782, 6656], [true, true, true]⟩,
  ⟨⟨2858, by decide⟩, [6653, 5905, 6657], [true, true, true]⟩,
  ⟨⟨2859, by decide⟩, [6654, 5906, 6657], [true, true, true]⟩,
  ⟨⟨2860, by decide⟩, [6653, 5141, 6658], [true, true, true]⟩,
  ⟨⟨2861, by decide⟩, [6654, 5142, 6658], [true, true, true]⟩,
  ⟨⟨2862, by decide⟩, [6653, 5039, 6661], [true, true, true]⟩,
  ⟨⟨2863, by decide⟩, [6654, 5040, 6661], [true, true, true]⟩,
  ⟨⟨2865, by decide⟩, [6662, 5019, 6666], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part037
