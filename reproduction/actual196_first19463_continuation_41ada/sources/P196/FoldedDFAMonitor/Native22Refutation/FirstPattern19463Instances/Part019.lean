import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22109, 22110, 22111, 22112, 22113, 22114, 22115, 22116.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part019
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2646, by decide⟩, [3414, 6249, 4950], [true, false, false]⟩,
  ⟨⟨2647, by decide⟩, [3423, 6254, 4950], [true, false, false]⟩,
  ⟨⟨2648, by decide⟩, [3428, 6258, 4950], [true, false, false]⟩,
  ⟨⟨2649, by decide⟩, [3431, 6260, 4950], [true, false, false]⟩,
  ⟨⟨2650, by decide⟩, [3432, 6261, 4950], [true, false, false]⟩,
  ⟨⟨2651, by decide⟩, [6260, 5782, 6263], [true, true, true]⟩,
  ⟨⟨2652, by decide⟩, [6261, 5783, 6263], [true, true, true]⟩,
  ⟨⟨2653, by decide⟩, [6260, 5905, 6264], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part019
