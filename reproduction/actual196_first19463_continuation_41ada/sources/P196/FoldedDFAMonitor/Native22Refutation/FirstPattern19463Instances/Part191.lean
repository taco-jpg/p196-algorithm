import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24150, 24151, 24152, 24153, 24154, 24157, 24158, 24159.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part191
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4687, by decide⟩, [3019, 9946, 4907], [true, false, false]⟩,
  ⟨⟨4688, by decide⟩, [3035, 9953, 4907], [true, false, false]⟩,
  ⟨⟨4689, by decide⟩, [3036, 9954, 4907], [true, false, false]⟩,
  ⟨⟨4690, by decide⟩, [9954, 5142, 9957], [true, true, true]⟩,
  ⟨⟨4691, by decide⟩, [9953, 5039, 9960], [true, true, true]⟩,
  ⟨⟨4694, by decide⟩, [9962, 5019, 9966], [true, true, true]⟩,
  ⟨⟨4695, by decide⟩, [9964, 5039, 9966], [true, true, true]⟩,
  ⟨⟨4696, by decide⟩, [9965, 5040, 9966], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part191
