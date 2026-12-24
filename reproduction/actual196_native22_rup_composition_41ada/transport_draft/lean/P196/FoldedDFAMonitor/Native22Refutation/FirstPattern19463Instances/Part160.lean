import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23806, 23807, 23808, 23811, 23812, 23813, 23814, 23818.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part160
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4343, by decide⟩, [9214, 5258, 9220], [true, true, true]⟩,
  ⟨⟨4344, by decide⟩, [9215, 5259, 9220], [true, true, true]⟩,
  ⟨⟨4345, by decide⟩, [9214, 5039, 9222], [true, true, true]⟩,
  ⟨⟨4348, by decide⟩, [4200, 9235, 5641], [true, false, false]⟩,
  ⟨⟨4349, by decide⟩, [4201, 9236, 5641], [true, false, false]⟩,
  ⟨⟨4350, by decide⟩, [4210, 9241, 5641], [true, false, false]⟩,
  ⟨⟨4351, by decide⟩, [9241, 5259, 9245], [true, true, true]⟩,
  ⟨⟨4355, by decide⟩, [4222, 9263, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part160
