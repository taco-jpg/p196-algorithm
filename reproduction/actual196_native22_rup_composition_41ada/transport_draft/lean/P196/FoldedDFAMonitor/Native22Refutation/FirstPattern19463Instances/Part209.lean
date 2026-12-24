import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 30207, 30208, 30209, 30213, 30214, 30219, 30220, 30221.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part209
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨10744, by decide⟩, [4726, 5445, 5452], [true, true, true]⟩,
  ⟨⟨10745, by decide⟩, [4728, 5445, 5453], [true, true, true]⟩,
  ⟨⟨10746, by decide⟩, [997, 11673, 11506], [true, true, true]⟩,
  ⟨⟨10750, by decide⟩, [11989, 3973, 11505], [true, true, true]⟩,
  ⟨⟨10751, by decide⟩, [996, 11673, 11505], [true, true, true]⟩,
  ⟨⟨10756, by decide⟩, [11677, 1336, 11514], [true, true, true]⟩,
  ⟨⟨10757, by decide⟩, [11677, 1327, 11506], [true, true, true]⟩,
  ⟨⟨10758, by decide⟩, [11677, 1326, 11505], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part209
