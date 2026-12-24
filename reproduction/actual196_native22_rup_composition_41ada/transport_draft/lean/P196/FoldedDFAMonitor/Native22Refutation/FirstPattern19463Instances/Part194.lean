import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24176, 24177, 24178, 24179, 24180, 24181, 24182, 24183.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part194
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4713, by decide⟩, [10028, 5040, 10033], [true, true, true]⟩,
  ⟨⟨4714, by decide⟩, [2311, 10034, 5916], [true, false, false]⟩,
  ⟨⟨4715, by decide⟩, [2331, 10041, 5916], [true, false, false]⟩,
  ⟨⟨4716, by decide⟩, [10041, 5141, 10044], [true, true, true]⟩,
  ⟨⟨4717, by decide⟩, [10034, 5019, 10047], [true, true, true]⟩,
  ⟨⟨4718, by decide⟩, [2353, 10054, 5916], [true, false, false]⟩,
  ⟨⟨4719, by decide⟩, [2354, 10055, 5916], [true, false, false]⟩,
  ⟨⟨4720, by decide⟩, [10054, 5258, 10059], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part194
