import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24059, 24060, 24061, 24062, 24063, 24064, 24065, 24066.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part181
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4596, by decide⟩, [2925, 9698, 5720], [true, false, false]⟩,
  ⟨⟨4597, by decide⟩, [2926, 9699, 5720], [true, false, false]⟩,
  ⟨⟨4598, by decide⟩, [9698, 5258, 9703], [true, true, true]⟩,
  ⟨⟨4599, by decide⟩, [9699, 5259, 9703], [true, true, true]⟩,
  ⟨⟨4600, by decide⟩, [9698, 5039, 9705], [true, true, true]⟩,
  ⟨⟨4601, by decide⟩, [2718, 9710, 5720], [true, false, false]⟩,
  ⟨⟨4602, by decide⟩, [2719, 9711, 5720], [true, false, false]⟩,
  ⟨⟨4603, by decide⟩, [2727, 9716, 5720], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part181
