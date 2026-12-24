import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23411, 23412, 23413, 23414, 23418, 23419, 23420, 23421.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part129
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3948, by decide⟩, [2617, 8590, 5496], [true, false, false]⟩,
  ⟨⟨3949, by decide⟩, [2618, 8591, 5496], [true, false, false]⟩,
  ⟨⟨3950, by decide⟩, [8590, 5905, 8593], [true, true, true]⟩,
  ⟨⟨3951, by decide⟩, [8591, 5040, 8597], [true, true, true]⟩,
  ⟨⟨3955, by decide⟩, [5523, 5289, 8612], [true, true, true]⟩,
  ⟨⟨3956, by decide⟩, [5523, 6009, 8613], [true, true, true]⟩,
  ⟨⟨3957, by decide⟩, [5527, 6013, 8613], [true, true, true]⟩,
  ⟨⟨3958, by decide⟩, [5528, 6014, 8613], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part129
