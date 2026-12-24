import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22883, 22884, 22885, 22886, 22887, 22888, 22889, 22890.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part090
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3420, by decide⟩, [5236, 5141, 7595], [true, true, true]⟩,
  ⟨⟨3421, by decide⟩, [5227, 5019, 7598], [true, true, true]⟩,
  ⟨⟨3422, by decide⟩, [3059, 7599, 5219], [true, false, false]⟩,
  ⟨⟨3423, by decide⟩, [3079, 7606, 5219], [true, false, false]⟩,
  ⟨⟨3424, by decide⟩, [3080, 7607, 5219], [true, false, false]⟩,
  ⟨⟨3425, by decide⟩, [7606, 5141, 7610], [true, true, true]⟩,
  ⟨⟨3426, by decide⟩, [7599, 5019, 7613], [true, true, true]⟩,
  ⟨⟨3427, by decide⟩, [7606, 5039, 7613], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part090
