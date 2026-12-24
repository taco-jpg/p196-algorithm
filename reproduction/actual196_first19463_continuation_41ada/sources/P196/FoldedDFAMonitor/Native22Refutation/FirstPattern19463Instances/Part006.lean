import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21871, 21872, 21873, 21874, 21875, 21876, 21877, 21878.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part006
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2408, by decide⟩, [4105, 5649, 5641], [true, false, false]⟩,
  ⟨⟨2409, by decide⟩, [4106, 5650, 5641], [true, false, false]⟩,
  ⟨⟨2410, by decide⟩, [4109, 5653, 5641], [true, false, false]⟩,
  ⟨⟨2411, by decide⟩, [4112, 5655, 5641], [true, false, false]⟩,
  ⟨⟨2412, by decide⟩, [4117, 5659, 5641], [true, false, false]⟩,
  ⟨⟨2413, by decide⟩, [4118, 5660, 5641], [true, false, false]⟩,
  ⟨⟨2414, by decide⟩, [4120, 5662, 5641], [true, false, false]⟩,
  ⟨⟨2415, by decide⟩, [4121, 5663, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part006
