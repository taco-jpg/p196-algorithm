import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24217, 24218, 24219, 24220, 24221, 24224, 24225, 24226.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part199
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4754, by decide⟩, [10170, 5782, 10173], [true, true, true]⟩,
  ⟨⟨4755, by decide⟩, [10171, 5906, 10174], [true, true, true]⟩,
  ⟨⟨4756, by decide⟩, [10170, 5141, 10175], [true, true, true]⟩,
  ⟨⟨4757, by decide⟩, [10171, 5142, 10175], [true, true, true]⟩,
  ⟨⟨4758, by decide⟩, [10170, 5039, 10178], [true, true, true]⟩,
  ⟨⟨4761, by decide⟩, [10192, 5604, 4982], [false, true, false]⟩,
  ⟨⟨4762, by decide⟩, [10193, 5808, 5384], [true, false, false]⟩,
  ⟨⟨4763, by decide⟩, [10193, 5808, 5384], [false, true, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part199
