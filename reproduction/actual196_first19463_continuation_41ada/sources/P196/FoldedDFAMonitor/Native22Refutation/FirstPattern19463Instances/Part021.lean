import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22126, 22128, 22129, 22132, 22133, 22134, 22138, 22141.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part021
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2663, by decide⟩, [6272, 5040, 6273], [true, true, true]⟩,
  ⟨⟨2665, by decide⟩, [6275, 5039, 6277], [true, true, true]⟩,
  ⟨⟨2666, by decide⟩, [6276, 5040, 6277], [true, true, true]⟩,
  ⟨⟨2669, by decide⟩, [6281, 5622, 6282], [true, true, true]⟩,
  ⟨⟨2670, by decide⟩, [6280, 5258, 6284], [true, true, true]⟩,
  ⟨⟨2671, by decide⟩, [6281, 5040, 6285], [true, true, true]⟩,
  ⟨⟨2675, by decide⟩, [6290, 5019, 6294], [true, true, true]⟩,
  ⟨⟨2678, by decide⟩, [6298, 5142, 6301], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part021
