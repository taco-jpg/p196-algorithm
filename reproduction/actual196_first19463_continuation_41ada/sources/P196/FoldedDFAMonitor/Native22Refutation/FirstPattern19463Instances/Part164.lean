import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23864, 23865, 23866, 23867, 23868, 23869, 23870, 23872.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part164
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4401, by decide⟩, [3957, 9347, 5641], [true, false, false]⟩,
  ⟨⟨4402, by decide⟩, [3958, 9348, 5641], [true, false, false]⟩,
  ⟨⟨4403, by decide⟩, [3966, 9353, 5641], [true, false, false]⟩,
  ⟨⟨4404, by decide⟩, [3967, 9354, 5641], [true, false, false]⟩,
  ⟨⟨4405, by decide⟩, [9353, 5141, 9356], [true, true, true]⟩,
  ⟨⟨4406, by decide⟩, [9354, 5142, 9356], [true, true, true]⟩,
  ⟨⟨4407, by decide⟩, [9353, 5039, 9359], [true, true, true]⟩,
  ⟨⟨4409, by decide⟩, [9361, 5141, 9363], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part164
