import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22461, 22462, 22463, 22464, 22465, 22466, 22467, 22468.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part050
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2998, by decide⟩, [6897, 5258, 6902], [true, true, true]⟩,
  ⟨⟨2999, by decide⟩, [6898, 5259, 6902], [true, true, true]⟩,
  ⟨⟨3000, by decide⟩, [6890, 5019, 6904], [true, true, true]⟩,
  ⟨⟨3001, by decide⟩, [6897, 5039, 6904], [true, true, true]⟩,
  ⟨⟨3002, by decide⟩, [6898, 5040, 6904], [true, true, true]⟩,
  ⟨⟨3003, by decide⟩, [1274, 6910, 4961], [true, false, false]⟩,
  ⟨⟨3004, by decide⟩, [1275, 6911, 4961], [true, false, false]⟩,
  ⟨⟨3005, by decide⟩, [1276, 6912, 4961], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part050
