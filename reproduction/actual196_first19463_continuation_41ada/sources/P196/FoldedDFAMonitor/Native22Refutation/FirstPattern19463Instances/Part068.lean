import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22615, 22616, 22617, 22618, 22619, 22620, 22621, 22622.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part068
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3152, by decide⟩, [7196, 5039, 7198], [true, true, true]⟩,
  ⟨⟨3153, by decide⟩, [7197, 5040, 7198], [true, true, true]⟩,
  ⟨⟨3154, by decide⟩, [5072, 5783, 7200], [true, true, true]⟩,
  ⟨⟨3155, by decide⟩, [5071, 5905, 7201], [true, true, true]⟩,
  ⟨⟨3156, by decide⟩, [5072, 5906, 7201], [true, true, true]⟩,
  ⟨⟨3157, by decide⟩, [5071, 5621, 7202], [true, true, true]⟩,
  ⟨⟨3158, by decide⟩, [5071, 5141, 7203], [true, true, true]⟩,
  ⟨⟨3159, by decide⟩, [5072, 5142, 7203], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part068
