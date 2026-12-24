import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22311, 22313, 22314, 22315, 22316, 22317, 22318, 22319.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part036
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2848, by decide⟩, [6634, 5039, 6636], [true, true, true]⟩,
  ⟨⟨2850, by decide⟩, [3238, 6640, 4950], [true, false, false]⟩,
  ⟨⟨2851, by decide⟩, [3239, 6641, 4950], [true, false, false]⟩,
  ⟨⟨2852, by decide⟩, [3246, 6646, 4950], [true, false, false]⟩,
  ⟨⟨2853, by decide⟩, [3247, 6647, 4950], [true, false, false]⟩,
  ⟨⟨2854, by decide⟩, [3253, 6651, 4950], [true, false, false]⟩,
  ⟨⟨2855, by decide⟩, [3255, 6653, 4950], [true, false, false]⟩,
  ⟨⟨2856, by decide⟩, [3256, 6654, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part036
