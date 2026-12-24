import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23146, 23147, 23148, 23149, 23150, 23151, 23155, 23156.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part114
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3683, by decide⟩, [5444, 5621, 8129], [true, true, true]⟩,
  ⟨⟨3684, by decide⟩, [5445, 5622, 8129], [true, true, true]⟩,
  ⟨⟨3685, by decide⟩, [5444, 5141, 8130], [true, true, true]⟩,
  ⟨⟨3686, by decide⟩, [5445, 5142, 8130], [true, true, true]⟩,
  ⟨⟨3687, by decide⟩, [5444, 5039, 8132], [true, true, true]⟩,
  ⟨⟨3688, by decide⟩, [5445, 5040, 8132], [true, true, true]⟩,
  ⟨⟨3692, by decide⟩, [8137, 5782, 8139], [true, true, true]⟩,
  ⟨⟨3693, by decide⟩, [8135, 5019, 8140], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part114
