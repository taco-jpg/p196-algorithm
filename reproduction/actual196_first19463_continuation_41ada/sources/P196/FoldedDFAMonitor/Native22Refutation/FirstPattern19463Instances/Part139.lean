import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23596, 23597, 23598, 23599, 23600, 23601, 23602, 23604.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part139
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4133, by decide⟩, [2674, 8824, 5496], [true, false, false]⟩,
  ⟨⟨4134, by decide⟩, [2675, 8825, 5496], [true, false, false]⟩,
  ⟨⟨4135, by decide⟩, [2683, 8830, 5496], [true, false, false]⟩,
  ⟨⟨4136, by decide⟩, [2684, 8831, 5496], [true, false, false]⟩,
  ⟨⟨4137, by decide⟩, [8830, 5258, 8835], [true, true, true]⟩,
  ⟨⟨4138, by decide⟩, [8831, 5259, 8835], [true, true, true]⟩,
  ⟨⟨4139, by decide⟩, [8830, 5039, 8837], [true, true, true]⟩,
  ⟨⟨4141, by decide⟩, [8840, 5039, 8841], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part139
