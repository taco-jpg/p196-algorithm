import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24278, 27255, 27256, 27257, 27258, 27259, 27260, 27261.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part200
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4815, by decide⟩, [10200, 6019, 5384], [false, true, false]⟩,
  ⟨⟨7792, by decide⟩, [743, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7793, by decide⟩, [765, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7794, by decide⟩, [787, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7795, by decide⟩, [809, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7796, by decide⟩, [831, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7797, by decide⟩, [853, 10214, 10228], [true, true, true]⟩,
  ⟨⟨7798, by decide⟩, [875, 10214, 10228], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part200
