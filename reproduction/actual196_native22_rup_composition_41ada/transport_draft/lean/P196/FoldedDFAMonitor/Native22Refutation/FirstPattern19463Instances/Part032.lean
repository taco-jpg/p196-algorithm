import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22257, 22258, 22259, 22261, 22262, 22265, 22266, 22267.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part032
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2794, by decide⟩, [6543, 5019, 6547], [true, true, true]⟩,
  ⟨⟨2795, by decide⟩, [6545, 5039, 6547], [true, true, true]⟩,
  ⟨⟨2796, by decide⟩, [6546, 5040, 6547], [true, true, true]⟩,
  ⟨⟨2798, by decide⟩, [6549, 5141, 6551], [true, true, true]⟩,
  ⟨⟨2799, by decide⟩, [6550, 5142, 6551], [true, true, true]⟩,
  ⟨⟨2802, by decide⟩, [6552, 5019, 6556], [true, true, true]⟩,
  ⟨⟨2803, by decide⟩, [6554, 5039, 6556], [true, true, true]⟩,
  ⟨⟨2804, by decide⟩, [6555, 5040, 6556], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part032
