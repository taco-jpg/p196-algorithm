import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23908, 23909, 23910, 23911, 23912, 23913, 23914, 23915.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part168
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4445, by decide⟩, [9435, 5039, 9437], [true, true, true]⟩,
  ⟨⟨4446, by decide⟩, [9436, 5040, 9437], [true, true, true]⟩,
  ⟨⟨4447, by decide⟩, [4015, 9443, 5641], [true, false, false]⟩,
  ⟨⟨4448, by decide⟩, [4016, 9444, 5641], [true, false, false]⟩,
  ⟨⟨4449, by decide⟩, [4018, 9446, 5641], [true, false, false]⟩,
  ⟨⟨4450, by decide⟩, [4023, 9449, 5641], [true, false, false]⟩,
  ⟨⟨4451, by decide⟩, [4024, 9450, 5641], [true, false, false]⟩,
  ⟨⟨4452, by decide⟩, [4027, 9453, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part168
