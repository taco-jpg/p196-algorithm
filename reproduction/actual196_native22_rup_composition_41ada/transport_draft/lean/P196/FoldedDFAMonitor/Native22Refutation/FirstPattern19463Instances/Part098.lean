import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22950, 22951, 22952, 22954, 22955, 22956, 22957, 22958.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part098
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3487, by decide⟩, [7753, 5019, 7769], [true, true, true]⟩,
  ⟨⟨3488, by decide⟩, [7760, 5039, 7769], [true, true, true]⟩,
  ⟨⟨3489, by decide⟩, [7761, 5040, 7769], [true, true, true]⟩,
  ⟨⟨3491, by decide⟩, [7785, 5906, 7786], [true, true, true]⟩,
  ⟨⟨3492, by decide⟩, [7785, 5040, 7787], [true, true, true]⟩,
  ⟨⟨3493, by decide⟩, [7788, 5019, 7791], [true, true, true]⟩,
  ⟨⟨3494, by decide⟩, [7789, 5039, 7791], [true, true, true]⟩,
  ⟨⟨3495, by decide⟩, [7790, 5040, 7791], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part098
