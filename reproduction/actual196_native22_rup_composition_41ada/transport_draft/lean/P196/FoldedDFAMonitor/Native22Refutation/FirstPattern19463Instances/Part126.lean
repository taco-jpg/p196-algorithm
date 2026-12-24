import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23379, 23380, 23381, 23382, 23383, 23384, 23385, 23387.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part126
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3916, by decide⟩, [8383, 5039, 8507], [true, true, true]⟩,
  ⟨⟨3917, by decide⟩, [8384, 5040, 8507], [true, true, true]⟩,
  ⟨⟨3918, by decide⟩, [2402, 8509, 5496], [true, false, false]⟩,
  ⟨⟨3919, by decide⟩, [2410, 8514, 5496], [true, false, false]⟩,
  ⟨⟨3920, by decide⟩, [2411, 8515, 5496], [true, false, false]⟩,
  ⟨⟨3921, by decide⟩, [2419, 8520, 5496], [true, false, false]⟩,
  ⟨⟨3922, by decide⟩, [8520, 5141, 8523], [true, true, true]⟩,
  ⟨⟨3924, by decide⟩, [8528, 5040, 8529], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part126
