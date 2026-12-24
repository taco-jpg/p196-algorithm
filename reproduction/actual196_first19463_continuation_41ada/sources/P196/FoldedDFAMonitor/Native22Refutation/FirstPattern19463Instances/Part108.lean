import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23096, 23097, 23098, 23099, 23100, 23101, 23102, 23103.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part108
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3633, by decide⟩, [682, 8027, 5363], [true, false, false]⟩,
  ⟨⟨3634, by decide⟩, [703, 8031, 5363], [true, false, false]⟩,
  ⟨⟨3635, by decide⟩, [8031, 5142, 8032], [true, true, true]⟩,
  ⟨⟨3636, by decide⟩, [8027, 5019, 8034], [true, true, true]⟩,
  ⟨⟨3637, by decide⟩, [8031, 5040, 8034], [true, true, true]⟩,
  ⟨⟨3638, by decide⟩, [528, 8035, 5363], [true, false, false]⟩,
  ⟨⟨3639, by decide⟩, [548, 8042, 5363], [true, false, false]⟩,
  ⟨⟨3640, by decide⟩, [549, 8043, 5363], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part108
