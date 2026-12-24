import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23467, 23468, 23469, 23470, 23476, 23477, 23492, 23493.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part133
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4004, by decide⟩, [8661, 5621, 8666], [true, true, true]⟩,
  ⟨⟨4005, by decide⟩, [8659, 5254, 8667], [true, true, true]⟩,
  ⟨⟨4006, by decide⟩, [8653, 5019, 8669], [true, true, true]⟩,
  ⟨⟨4007, by decide⟩, [8661, 5039, 8669], [true, true, true]⟩,
  ⟨⟨4013, by decide⟩, [8675, 5142, 8678], [true, true, true]⟩,
  ⟨⟨4014, by decide⟩, [8675, 5040, 8680], [true, true, true]⟩,
  ⟨⟨4029, by decide⟩, [8688, 5782, 8691], [true, true, true]⟩,
  ⟨⟨4030, by decide⟩, [8688, 5905, 8692], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part133
