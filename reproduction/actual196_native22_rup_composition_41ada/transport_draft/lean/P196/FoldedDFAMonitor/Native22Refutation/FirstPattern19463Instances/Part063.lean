import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22573, 22574, 22575, 22576, 22577, 22578, 22579, 22580.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part063
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3110, by decide⟩, [1804, 7135, 5047], [true, false, false]⟩,
  ⟨⟨3111, by decide⟩, [7134, 5782, 7137], [true, true, true]⟩,
  ⟨⟨3112, by decide⟩, [7135, 5783, 7137], [true, true, true]⟩,
  ⟨⟨3113, by decide⟩, [7132, 6035, 7138], [true, true, true]⟩,
  ⟨⟨3114, by decide⟩, [7134, 5905, 7139], [true, true, true]⟩,
  ⟨⟨3115, by decide⟩, [7135, 5906, 7139], [true, true, true]⟩,
  ⟨⟨3116, by decide⟩, [7134, 5141, 7140], [true, true, true]⟩,
  ⟨⟨3117, by decide⟩, [7135, 5142, 7140], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part063
