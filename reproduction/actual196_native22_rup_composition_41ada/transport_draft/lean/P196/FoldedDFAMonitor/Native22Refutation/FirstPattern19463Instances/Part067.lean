import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22605, 22606, 22607, 22608, 22609, 22610, 22611, 22614.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part067
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3142, by decide⟩, [7184, 5905, 7188], [true, true, true]⟩,
  ⟨⟨3143, by decide⟩, [7185, 5622, 7189], [true, true, true]⟩,
  ⟨⟨3144, by decide⟩, [7184, 5141, 7190], [true, true, true]⟩,
  ⟨⟨3145, by decide⟩, [7185, 5142, 7190], [true, true, true]⟩,
  ⟨⟨3146, by decide⟩, [7175, 5019, 7193], [true, true, true]⟩,
  ⟨⟨3147, by decide⟩, [7184, 5039, 7193], [true, true, true]⟩,
  ⟨⟨3148, by decide⟩, [7185, 5040, 7193], [true, true, true]⟩,
  ⟨⟨3151, by decide⟩, [7194, 5019, 7198], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part067
