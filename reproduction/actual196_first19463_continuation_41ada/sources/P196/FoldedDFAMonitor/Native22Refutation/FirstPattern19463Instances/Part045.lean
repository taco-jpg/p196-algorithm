import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22421, 22422, 22423, 22424, 22425, 22426, 22427, 22428.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part045
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2958, by decide⟩, [1166, 6832, 4961], [true, false, false]⟩,
  ⟨⟨2959, by decide⟩, [6832, 5828, 6834], [true, true, true]⟩,
  ⟨⟨2960, by decide⟩, [6831, 5905, 6835], [true, true, true]⟩,
  ⟨⟨2961, by decide⟩, [6831, 5621, 6836], [true, true, true]⟩,
  ⟨⟨2962, by decide⟩, [6832, 5622, 6836], [true, true, true]⟩,
  ⟨⟨2963, by decide⟩, [6831, 5141, 6837], [true, true, true]⟩,
  ⟨⟨2964, by decide⟩, [6832, 5142, 6837], [true, true, true]⟩,
  ⟨⟨2965, by decide⟩, [6832, 5259, 6838], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part045
