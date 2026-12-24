import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27262, 27263, 27264, 27265, 27266, 27267, 27268, 27269.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part201
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨7799, by decide⟩, [1294, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7800, by decide⟩, [1316, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7801, by decide⟩, [1338, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7802, by decide⟩, [1382, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7803, by decide⟩, [1404, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7804, by decide⟩, [1426, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7805, by decide⟩, [1448, 10216, 10228], [true, true, true]⟩,
  ⟨⟨7806, by decide⟩, [1580, 10217, 10228], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part201
