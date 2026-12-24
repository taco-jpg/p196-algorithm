import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22231, 22232, 22233, 22234, 22235, 22236, 22237, 22238.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part030
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2768, by decide⟩, [3206, 6518, 4950], [true, false, false]⟩,
  ⟨⟨2769, by decide⟩, [3211, 6521, 4950], [true, false, false]⟩,
  ⟨⟨2770, by decide⟩, [3212, 6522, 4950], [true, false, false]⟩,
  ⟨⟨2771, by decide⟩, [6521, 5782, 6524], [true, true, true]⟩,
  ⟨⟨2772, by decide⟩, [6522, 5783, 6524], [true, true, true]⟩,
  ⟨⟨2773, by decide⟩, [6521, 5905, 6525], [true, true, true]⟩,
  ⟨⟨2774, by decide⟩, [6522, 5906, 6525], [true, true, true]⟩,
  ⟨⟨2775, by decide⟩, [6521, 5621, 6526], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part030
