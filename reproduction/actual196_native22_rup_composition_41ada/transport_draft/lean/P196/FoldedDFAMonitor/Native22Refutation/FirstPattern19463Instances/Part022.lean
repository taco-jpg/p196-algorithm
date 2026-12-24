import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22142, 22143, 22144, 22145, 22146, 22147, 22148, 22149.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part022
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2679, by decide⟩, [6295, 5019, 6302], [true, true, true]⟩,
  ⟨⟨2680, by decide⟩, [3436, 6305, 4950], [true, false, false]⟩,
  ⟨⟨2681, by decide⟩, [3444, 6311, 4950], [true, false, false]⟩,
  ⟨⟨2682, by decide⟩, [3445, 6312, 4950], [true, false, false]⟩,
  ⟨⟨2683, by decide⟩, [3450, 6316, 4950], [true, false, false]⟩,
  ⟨⟨2684, by decide⟩, [3453, 6318, 4950], [true, false, false]⟩,
  ⟨⟨2685, by decide⟩, [3454, 6319, 4950], [true, false, false]⟩,
  ⟨⟨2686, by decide⟩, [6318, 5782, 6321], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part022
