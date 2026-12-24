import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23137, 23138, 23140, 23141, 23142, 23143, 23144, 23145.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part113
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3674, by decide⟩, [8116, 6035, 8117], [true, true, true]⟩,
  ⟨⟨3675, by decide⟩, [8118, 5019, 8119], [true, true, true]⟩,
  ⟨⟨3677, by decide⟩, [5444, 6013, 8126], [true, true, true]⟩,
  ⟨⟨3678, by decide⟩, [5445, 6014, 8126], [true, true, true]⟩,
  ⟨⟨3679, by decide⟩, [5444, 5782, 8127], [true, true, true]⟩,
  ⟨⟨3680, by decide⟩, [5445, 5783, 8127], [true, true, true]⟩,
  ⟨⟨3681, by decide⟩, [5444, 5905, 8128], [true, true, true]⟩,
  ⟨⟨3682, by decide⟩, [5445, 5906, 8128], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part113
