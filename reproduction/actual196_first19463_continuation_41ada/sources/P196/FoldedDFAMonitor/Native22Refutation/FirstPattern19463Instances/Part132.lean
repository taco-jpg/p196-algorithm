import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23444, 23445, 23447, 23448, 23449, 23456, 23465, 23466.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part132
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3981, by decide⟩, [8627, 5141, 8631], [true, true, true]⟩,
  ⟨⟨3982, by decide⟩, [8628, 5040, 8634], [true, true, true]⟩,
  ⟨⟨3984, by decide⟩, [8637, 5621, 8638], [true, true, true]⟩,
  ⟨⟨3985, by decide⟩, [8635, 5019, 8639], [true, true, true]⟩,
  ⟨⟨3986, by decide⟩, [8637, 5039, 8639], [true, true, true]⟩,
  ⟨⟨3993, by decide⟩, [8646, 5040, 8652], [true, true, true]⟩,
  ⟨⟨4002, by decide⟩, [8662, 5783, 8664], [true, true, true]⟩,
  ⟨⟨4003, by decide⟩, [8654, 5604, 8666], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part132
