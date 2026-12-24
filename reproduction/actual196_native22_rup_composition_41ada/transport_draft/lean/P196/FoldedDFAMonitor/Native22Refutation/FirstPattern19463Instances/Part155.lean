import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23757, 23758, 23759, 23760, 23761, 23762, 23763, 23764.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part155
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4294, by decide⟩, [4134, 9129, 5641], [true, false, false]⟩,
  ⟨⟨4295, by decide⟩, [4143, 9134, 5641], [true, false, false]⟩,
  ⟨⟨4296, by decide⟩, [4144, 9135, 5641], [true, false, false]⟩,
  ⟨⟨4297, by decide⟩, [9134, 5782, 9137], [true, true, true]⟩,
  ⟨⟨4298, by decide⟩, [9134, 5905, 9138], [true, true, true]⟩,
  ⟨⟨4299, by decide⟩, [9134, 5141, 9139], [true, true, true]⟩,
  ⟨⟨4300, by decide⟩, [9135, 5142, 9139], [true, true, true]⟩,
  ⟨⟨4301, by decide⟩, [9134, 5039, 9142], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part155
