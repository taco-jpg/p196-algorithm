import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27286, 27287, 27288, 27289, 27290, 27291, 27292, 27293.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part204
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨7823, by decide⟩, [4624, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7824, by decide⟩, [4646, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7825, by decide⟩, [4668, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7826, by decide⟩, [4712, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7827, by decide⟩, [4734, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7828, by decide⟩, [4756, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7829, by decide⟩, [4778, 10232, 10228], [true, true, true]⟩,
  ⟨⟨7830, by decide⟩, [4800, 10232, 10228], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part204
