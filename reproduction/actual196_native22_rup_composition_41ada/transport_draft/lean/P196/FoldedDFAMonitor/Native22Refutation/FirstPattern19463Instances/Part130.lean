import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23422, 23423, 23424, 23425, 23426, 23427, 23428, 23429.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part130
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3959, by decide⟩, [5523, 5778, 8614], [true, true, true]⟩,
  ⟨⟨3960, by decide⟩, [5527, 5782, 8614], [true, true, true]⟩,
  ⟨⟨3961, by decide⟩, [5528, 5783, 8614], [true, true, true]⟩,
  ⟨⟨3962, by decide⟩, [5523, 6034, 8615], [true, true, true]⟩,
  ⟨⟨3963, by decide⟩, [5527, 6038, 8615], [true, true, true]⟩,
  ⟨⟨3964, by decide⟩, [5528, 6039, 8615], [true, true, true]⟩,
  ⟨⟨3965, by decide⟩, [5527, 5905, 8616], [true, true, true]⟩,
  ⟨⟨3966, by decide⟩, [5528, 5906, 8616], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part130
