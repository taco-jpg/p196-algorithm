import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23766, 23767, 23768, 23769, 23770, 23771, 23772, 23773.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part156
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4303, by decide⟩, [9144, 5141, 9146], [true, true, true]⟩,
  ⟨⟨4304, by decide⟩, [9145, 5142, 9146], [true, true, true]⟩,
  ⟨⟨4305, by decide⟩, [4148, 9157, 5641], [true, false, false]⟩,
  ⟨⟨4306, by decide⟩, [4150, 9158, 5641], [true, false, false]⟩,
  ⟨⟨4307, by decide⟩, [4157, 9163, 5641], [true, false, false]⟩,
  ⟨⟨4308, by decide⟩, [4162, 9167, 5641], [true, false, false]⟩,
  ⟨⟨4309, by decide⟩, [4165, 9169, 5641], [true, false, false]⟩,
  ⟨⟨4310, by decide⟩, [4166, 9170, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part156
