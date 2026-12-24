import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24034, 24035, 24036, 24037, 24038, 24039, 24040, 24041.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part178
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4571, by decide⟩, [5738, 5906, 9668], [true, true, true]⟩,
  ⟨⟨4572, by decide⟩, [5848, 6012, 9675], [true, true, true]⟩,
  ⟨⟨4573, by decide⟩, [5849, 6013, 9675], [true, true, true]⟩,
  ⟨⟨4574, by decide⟩, [5848, 5781, 9676], [true, true, true]⟩,
  ⟨⟨4575, by decide⟩, [5849, 5782, 9676], [true, true, true]⟩,
  ⟨⟨4576, by decide⟩, [5850, 5783, 9676], [true, true, true]⟩,
  ⟨⟨4577, by decide⟩, [5848, 5826, 9677], [true, true, true]⟩,
  ⟨⟨4578, by decide⟩, [5848, 6037, 9678], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part178
