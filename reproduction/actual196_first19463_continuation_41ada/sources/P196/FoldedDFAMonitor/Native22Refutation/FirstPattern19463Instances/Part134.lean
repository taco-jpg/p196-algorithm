import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23494, 23495, 23496, 23507, 23508, 23515, 23516, 23517.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part134
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4031, by decide⟩, [8681, 5019, 8696], [true, true, true]⟩,
  ⟨⟨4032, by decide⟩, [8688, 5039, 8696], [true, true, true]⟩,
  ⟨⟨4033, by decide⟩, [8689, 5040, 8696], [true, true, true]⟩,
  ⟨⟨4044, by decide⟩, [8704, 5141, 8707], [true, true, true]⟩,
  ⟨⟨4045, by decide⟩, [8697, 5019, 8710], [true, true, true]⟩,
  ⟨⟨4052, by decide⟩, [8717, 5621, 8720], [true, true, true]⟩,
  ⟨⟨4053, by decide⟩, [8711, 5019, 8724], [true, true, true]⟩,
  ⟨⟨4054, by decide⟩, [8717, 5039, 8724], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part134
