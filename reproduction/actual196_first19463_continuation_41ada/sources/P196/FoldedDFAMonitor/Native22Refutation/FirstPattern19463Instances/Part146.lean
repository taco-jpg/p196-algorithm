import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23670, 23673, 23674, 23675, 23676, 23677, 23678, 23679.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part146
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4207, by decide⟩, [8954, 5254, 8956], [true, true, true]⟩,
  ⟨⟨4210, by decide⟩, [8962, 5141, 8963], [true, true, true]⟩,
  ⟨⟨4211, by decide⟩, [2534, 8965, 5496], [true, false, false]⟩,
  ⟨⟨4212, by decide⟩, [2542, 8969, 5496], [true, false, false]⟩,
  ⟨⟨4213, by decide⟩, [2551, 8974, 5496], [true, false, false]⟩,
  ⟨⟨4214, by decide⟩, [2552, 8975, 5496], [true, false, false]⟩,
  ⟨⟨4215, by decide⟩, [8974, 5141, 8978], [true, true, true]⟩,
  ⟨⟨4216, by decide⟩, [8974, 5039, 8981], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part146
