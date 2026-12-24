import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23699, 23700, 23702, 23703, 23704, 23705, 23706, 23707.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part149
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4236, by decide⟩, [9018, 5039, 9020], [true, true, true]⟩,
  ⟨⟨4237, by decide⟩, [9019, 5040, 9020], [true, true, true]⟩,
  ⟨⟨4239, by decide⟩, [9022, 5039, 9023], [true, true, true]⟩,
  ⟨⟨4240, by decide⟩, [3883, 9038, 5641], [true, false, false]⟩,
  ⟨⟨4241, by decide⟩, [3885, 9039, 5641], [true, false, false]⟩,
  ⟨⟨4242, by decide⟩, [3891, 9042, 5641], [true, false, false]⟩,
  ⟨⟨4243, by decide⟩, [3892, 9043, 5641], [true, false, false]⟩,
  ⟨⟨4244, by decide⟩, [3900, 9048, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part149
