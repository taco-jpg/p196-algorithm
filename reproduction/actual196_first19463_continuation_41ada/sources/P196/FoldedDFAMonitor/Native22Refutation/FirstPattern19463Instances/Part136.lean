import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23560, 23561, 23562, 23563, 23564, 23565, 23566, 23567.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part136
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4097, by decide⟩, [2644, 8767, 5496], [true, false, false]⟩,
  ⟨⟨4098, by decide⟩, [2646, 8768, 5496], [true, false, false]⟩,
  ⟨⟨4099, by decide⟩, [2652, 8773, 5496], [true, false, false]⟩,
  ⟨⟨4100, by decide⟩, [2653, 8774, 5496], [true, false, false]⟩,
  ⟨⟨4101, by decide⟩, [2658, 8778, 5496], [true, false, false]⟩,
  ⟨⟨4102, by decide⟩, [2661, 8780, 5496], [true, false, false]⟩,
  ⟨⟨4103, by decide⟩, [2662, 8781, 5496], [true, false, false]⟩,
  ⟨⟨4104, by decide⟩, [8780, 5621, 8784], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part136
