import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22003, 22004, 22005, 22009, 22010, 22011, 22012, 22013.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part009
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2540, by decide⟩, [2902, 5848, 5720], [true, false, false]⟩,
  ⟨⟨2541, by decide⟩, [2903, 5849, 5720], [true, false, false]⟩,
  ⟨⟨2542, by decide⟩, [2904, 5850, 5720], [true, false, false]⟩,
  ⟨⟨2546, by decide⟩, [3150, 6046, 4950], [true, false, false]⟩,
  ⟨⟨2547, by decide⟩, [3158, 6052, 4950], [true, false, false]⟩,
  ⟨⟨2548, by decide⟩, [3159, 6053, 4950], [true, false, false]⟩,
  ⟨⟨2549, by decide⟩, [3167, 6058, 4950], [true, false, false]⟩,
  ⟨⟨2550, by decide⟩, [3168, 6059, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part009
