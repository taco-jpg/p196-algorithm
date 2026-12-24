import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23971, 23972, 23973, 23976, 23977, 23979, 23980, 23981.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part173
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4508, by decide⟩, [9524, 5142, 9528], [true, true, true]⟩,
  ⟨⟨4509, by decide⟩, [9523, 5039, 9531], [true, true, true]⟩,
  ⟨⟨4510, by decide⟩, [9524, 5040, 9531], [true, true, true]⟩,
  ⟨⟨4513, by decide⟩, [9534, 5141, 9536], [true, true, true]⟩,
  ⟨⟨4514, by decide⟩, [9535, 5142, 9536], [true, true, true]⟩,
  ⟨⟨4516, by decide⟩, [9537, 5019, 9541], [true, true, true]⟩,
  ⟨⟨4517, by decide⟩, [9539, 5039, 9541], [true, true, true]⟩,
  ⟨⟨4518, by decide⟩, [9540, 5040, 9541], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part173
