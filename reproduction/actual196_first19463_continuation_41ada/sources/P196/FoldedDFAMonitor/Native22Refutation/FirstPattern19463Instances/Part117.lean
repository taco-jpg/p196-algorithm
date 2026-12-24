import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23195, 23196, 23197, 23198, 23199, 23206, 23207, 23214.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part117
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3732, by decide⟩, [5461, 5622, 8181], [true, true, true]⟩,
  ⟨⟨3733, by decide⟩, [5458, 5254, 8182], [true, true, true]⟩,
  ⟨⟨3734, by decide⟩, [5460, 5258, 8182], [true, true, true]⟩,
  ⟨⟨3735, by decide⟩, [5461, 5259, 8182], [true, true, true]⟩,
  ⟨⟨3736, by decide⟩, [5461, 4934, 8183], [true, true, true]⟩,
  ⟨⟨3743, by decide⟩, [8187, 5141, 8190], [true, true, true]⟩,
  ⟨⟨3744, by decide⟩, [8188, 5142, 8190], [true, true, true]⟩,
  ⟨⟨3751, by decide⟩, [8195, 5141, 8198], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part117
