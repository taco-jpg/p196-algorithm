import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24192, 24193, 24194, 24195, 24196, 24197, 24198, 24199.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part196
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4729, by decide⟩, [10079, 5040, 10084], [true, true, true]⟩,
  ⟨⟨4730, by decide⟩, [1959, 10095, 5977], [true, false, false]⟩,
  ⟨⟨4731, by decide⟩, [1979, 10097, 5977], [true, false, false]⟩,
  ⟨⟨4732, by decide⟩, [1980, 10098, 5977], [true, false, false]⟩,
  ⟨⟨4733, by decide⟩, [10095, 5019, 10099], [true, true, true]⟩,
  ⟨⟨4734, by decide⟩, [10097, 5039, 10099], [true, true, true]⟩,
  ⟨⟨4735, by decide⟩, [10098, 5040, 10099], [true, true, true]⟩,
  ⟨⟨4736, by decide⟩, [1997, 10101, 5977], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part196
