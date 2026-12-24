import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23942, 23943, 23944, 23951, 23953, 23958, 23961, 23962.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part171
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4479, by decide⟩, [9487, 5141, 9489], [true, true, true]⟩,
  ⟨⟨4480, by decide⟩, [9488, 5142, 9489], [true, true, true]⟩,
  ⟨⟨4481, by decide⟩, [9490, 5905, 9491], [true, true, true]⟩,
  ⟨⟨4488, by decide⟩, [9498, 5905, 9499], [true, true, true]⟩,
  ⟨⟨4490, by decide⟩, [9501, 5142, 9502], [true, true, true]⟩,
  ⟨⟨4495, by decide⟩, [9505, 5905, 9506], [true, true, true]⟩,
  ⟨⟨4498, by decide⟩, [4037, 9511, 5641], [true, false, false]⟩,
  ⟨⟨4499, by decide⟩, [4038, 9512, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part171
