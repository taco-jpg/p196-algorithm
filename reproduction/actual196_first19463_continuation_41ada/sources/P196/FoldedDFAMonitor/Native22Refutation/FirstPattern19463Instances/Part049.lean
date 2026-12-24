import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22453, 22454, 22455, 22456, 22457, 22458, 22459, 22460.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part049
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2990, by decide⟩, [6882, 5142, 6886], [true, true, true]⟩,
  ⟨⟨2991, by decide⟩, [6874, 5019, 6889], [true, true, true]⟩,
  ⟨⟨2992, by decide⟩, [6882, 5040, 6889], [true, true, true]⟩,
  ⟨⟨2993, by decide⟩, [1233, 6890, 4961], [true, false, false]⟩,
  ⟨⟨2994, by decide⟩, [1253, 6897, 4961], [true, false, false]⟩,
  ⟨⟨2995, by decide⟩, [1254, 6898, 4961], [true, false, false]⟩,
  ⟨⟨2996, by decide⟩, [6897, 5141, 6901], [true, true, true]⟩,
  ⟨⟨2997, by decide⟩, [6898, 5142, 6901], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part049
