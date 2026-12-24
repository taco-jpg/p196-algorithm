import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22056, 22057, 22058, 22059, 22060, 22061, 22062, 22063.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part014
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2593, by decide⟩, [3378, 6144, 4950], [true, false, false]⟩,
  ⟨⟨2594, by decide⟩, [3379, 6145, 4950], [true, false, false]⟩,
  ⟨⟨2595, by decide⟩, [3384, 6149, 4950], [true, false, false]⟩,
  ⟨⟨2596, by decide⟩, [3387, 6151, 4950], [true, false, false]⟩,
  ⟨⟨2597, by decide⟩, [3388, 6152, 4950], [true, false, false]⟩,
  ⟨⟨2598, by decide⟩, [6151, 5782, 6154], [true, true, true]⟩,
  ⟨⟨2599, by decide⟩, [6152, 5783, 6154], [true, true, true]⟩,
  ⟨⟨2600, by decide⟩, [6151, 5827, 6155], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part014
