import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24184, 24185, 24186, 24187, 24188, 24189, 24190, 24191.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part195
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4721, by decide⟩, [10055, 5259, 10059], [true, true, true]⟩,
  ⟨⟨4722, by decide⟩, [10054, 5039, 10061], [true, true, true]⟩,
  ⟨⟨4723, by decide⟩, [2113, 10072, 5916], [true, false, false]⟩,
  ⟨⟨4724, by decide⟩, [2133, 10078, 5916], [true, false, false]⟩,
  ⟨⟨4725, by decide⟩, [2134, 10079, 5916], [true, false, false]⟩,
  ⟨⟨4726, by decide⟩, [10078, 5905, 10081], [true, true, true]⟩,
  ⟨⟨4727, by decide⟩, [10072, 5019, 10084], [true, true, true]⟩,
  ⟨⟨4728, by decide⟩, [10078, 5039, 10084], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part195
