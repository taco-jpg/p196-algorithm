import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22891, 22892, 22893, 22894, 22895, 22896, 22897, 22898.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part091
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3428, by decide⟩, [7607, 5040, 7613], [true, true, true]⟩,
  ⟨⟨3429, by decide⟩, [3081, 7614, 5219], [true, false, false]⟩,
  ⟨⟨3430, by decide⟩, [3101, 7621, 5219], [true, false, false]⟩,
  ⟨⟨3431, by decide⟩, [3102, 7622, 5219], [true, false, false]⟩,
  ⟨⟨3432, by decide⟩, [7621, 5141, 7625], [true, true, true]⟩,
  ⟨⟨3433, by decide⟩, [7614, 5019, 7628], [true, true, true]⟩,
  ⟨⟨3434, by decide⟩, [7621, 5039, 7628], [true, true, true]⟩,
  ⟨⟨3435, by decide⟩, [7622, 5040, 7628], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part091
