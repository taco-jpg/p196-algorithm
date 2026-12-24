import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22536, 22537, 22538, 22539, 22540, 22541, 22543, 22544.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part059
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3073, by decide⟩, [7054, 5906, 7056], [true, true, true]⟩,
  ⟨⟨3074, by decide⟩, [7053, 5141, 7057], [true, true, true]⟩,
  ⟨⟨3075, by decide⟩, [7054, 5142, 7057], [true, true, true]⟩,
  ⟨⟨3076, by decide⟩, [7054, 5259, 7058], [true, true, true]⟩,
  ⟨⟨3077, by decide⟩, [7053, 5039, 7060], [true, true, true]⟩,
  ⟨⟨3078, by decide⟩, [7054, 5040, 7060], [true, true, true]⟩,
  ⟨⟨3080, by decide⟩, [7064, 5142, 7065], [true, true, true]⟩,
  ⟨⟨3081, by decide⟩, [7061, 5019, 7066], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part059
