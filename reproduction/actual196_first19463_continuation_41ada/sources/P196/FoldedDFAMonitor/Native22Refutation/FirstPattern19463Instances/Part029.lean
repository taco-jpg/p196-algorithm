import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22222, 22223, 22224, 22226, 22227, 22228, 22229, 22230.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part029
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2759, by decide⟩, [3519, 6485, 4950], [true, false, false]⟩,
  ⟨⟨2760, by decide⟩, [6485, 5141, 6488], [true, true, true]⟩,
  ⟨⟨2761, by decide⟩, [6492, 5141, 6493], [true, true, true]⟩,
  ⟨⟨2763, by decide⟩, [3194, 6507, 4950], [true, false, false]⟩,
  ⟨⟨2764, by decide⟩, [3195, 6508, 4950], [true, false, false]⟩,
  ⟨⟨2765, by decide⟩, [3197, 6510, 4950], [true, false, false]⟩,
  ⟨⟨2766, by decide⟩, [3202, 6514, 4950], [true, false, false]⟩,
  ⟨⟨2767, by decide⟩, [3203, 6515, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part029
