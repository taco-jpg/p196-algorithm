import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23624, 23625, 23626, 23627, 23628, 23629, 23630, 23632.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part142
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4161, by decide⟩, [8878, 5040, 8879], [true, true, true]⟩,
  ⟨⟨4162, by decide⟩, [2468, 8885, 5496], [true, false, false]⟩,
  ⟨⟨4163, by decide⟩, [2477, 8889, 5496], [true, false, false]⟩,
  ⟨⟨4164, by decide⟩, [2485, 8893, 5496], [true, false, false]⟩,
  ⟨⟨4165, by decide⟩, [2486, 8894, 5496], [true, false, false]⟩,
  ⟨⟨4166, by decide⟩, [8894, 5142, 8897], [true, true, true]⟩,
  ⟨⟨4167, by decide⟩, [8893, 5039, 8899], [true, true, true]⟩,
  ⟨⟨4169, by decide⟩, [8900, 5019, 8904], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part142
