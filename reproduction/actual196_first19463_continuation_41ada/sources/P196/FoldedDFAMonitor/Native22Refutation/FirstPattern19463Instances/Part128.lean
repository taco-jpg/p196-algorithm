import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23398, 23400, 23401, 23402, 23404, 23408, 23409, 23410.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part128
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3935, by decide⟩, [8553, 5040, 8558], [true, true, true]⟩,
  ⟨⟨3937, by decide⟩, [8559, 5019, 8563], [true, true, true]⟩,
  ⟨⟨3938, by decide⟩, [8561, 5039, 8563], [true, true, true]⟩,
  ⟨⟨3939, by decide⟩, [8562, 5040, 8563], [true, true, true]⟩,
  ⟨⟨3941, by decide⟩, [8565, 5040, 8566], [true, true, true]⟩,
  ⟨⟨3945, by decide⟩, [2602, 8579, 5496], [true, false, false]⟩,
  ⟨⟨3946, by decide⟩, [2608, 8584, 5496], [true, false, false]⟩,
  ⟨⟨3947, by decide⟩, [2609, 8585, 5496], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part128
