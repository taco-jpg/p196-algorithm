import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22910, 22911, 22912, 22913, 22914, 22915, 22916, 22917.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part093
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3447, by decide⟩, [7694, 5782, 7697], [true, true, true]⟩,
  ⟨⟨3448, by decide⟩, [7695, 5783, 7697], [true, true, true]⟩,
  ⟨⟨3449, by decide⟩, [7694, 5141, 7698], [true, true, true]⟩,
  ⟨⟨3450, by decide⟩, [7695, 5142, 7698], [true, true, true]⟩,
  ⟨⟨3451, by decide⟩, [7695, 5259, 7699], [true, true, true]⟩,
  ⟨⟨3452, by decide⟩, [7674, 5019, 7701], [true, true, true]⟩,
  ⟨⟨3453, by decide⟩, [7694, 5039, 7701], [true, true, true]⟩,
  ⟨⟨3454, by decide⟩, [7695, 5040, 7701], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part093
