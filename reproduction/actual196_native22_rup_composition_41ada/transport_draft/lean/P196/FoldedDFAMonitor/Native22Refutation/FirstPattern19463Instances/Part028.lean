import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22209, 22210, 22212, 22213, 22214, 22219, 22220, 22221.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part028
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2746, by decide⟩, [3494, 6441, 4950], [true, false, false]⟩,
  ⟨⟨2747, by decide⟩, [3498, 6443, 4950], [true, false, false]⟩,
  ⟨⟨2749, by decide⟩, [6450, 5019, 6454], [true, true, true]⟩,
  ⟨⟨2750, by decide⟩, [6452, 5039, 6454], [true, true, true]⟩,
  ⟨⟨2751, by decide⟩, [6453, 5040, 6454], [true, true, true]⟩,
  ⟨⟨2756, by decide⟩, [6465, 5019, 6471], [true, true, true]⟩,
  ⟨⟨2757, by decide⟩, [3510, 6479, 4950], [true, false, false]⟩,
  ⟨⟨2758, by decide⟩, [3511, 6480, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part028
