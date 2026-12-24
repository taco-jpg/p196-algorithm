import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22150, 22151, 22152, 22153, 22154, 22155, 22156, 22157.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part023
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2687, by decide⟩, [6319, 5783, 6321], [true, true, true]⟩,
  ⟨⟨2688, by decide⟩, [6316, 6035, 6322], [true, true, true]⟩,
  ⟨⟨2689, by decide⟩, [6319, 5906, 6323], [true, true, true]⟩,
  ⟨⟨2690, by decide⟩, [6318, 5141, 6324], [true, true, true]⟩,
  ⟨⟨2691, by decide⟩, [6319, 5142, 6324], [true, true, true]⟩,
  ⟨⟨2692, by decide⟩, [6318, 5258, 6325], [true, true, true]⟩,
  ⟨⟨2693, by decide⟩, [6319, 5259, 6325], [true, true, true]⟩,
  ⟨⟨2694, by decide⟩, [6318, 5039, 6327], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part023
