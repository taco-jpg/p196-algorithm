import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27278, 27279, 27280, 27281, 27282, 27283, 27284, 27285.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part203
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨7815, by decide⟩, [10227, 3610, 10228], [true, true, true]⟩,
  ⟨⟨7816, by decide⟩, [4382, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7817, by decide⟩, [4404, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7818, by decide⟩, [4426, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7819, by decide⟩, [4470, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7820, by decide⟩, [4492, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7821, by decide⟩, [4514, 10231, 10228], [true, true, true]⟩,
  ⟨⟨7822, by decide⟩, [4536, 10231, 10228], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part203
