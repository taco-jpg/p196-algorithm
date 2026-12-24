import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23430, 23431, 23432, 23433, 23434, 23435, 23436, 23437.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part131
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3967, by decide⟩, [5523, 5617, 8617], [true, true, true]⟩,
  ⟨⟨3968, by decide⟩, [5527, 5621, 8617], [true, true, true]⟩,
  ⟨⟨3969, by decide⟩, [5528, 5622, 8617], [true, true, true]⟩,
  ⟨⟨3970, by decide⟩, [5523, 5254, 8618], [true, true, true]⟩,
  ⟨⟨3971, by decide⟩, [5527, 5258, 8618], [true, true, true]⟩,
  ⟨⟨3972, by decide⟩, [5528, 5259, 8618], [true, true, true]⟩,
  ⟨⟨3973, by decide⟩, [5527, 5039, 8620], [true, true, true]⟩,
  ⟨⟨3974, by decide⟩, [5528, 5040, 8620], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part131
