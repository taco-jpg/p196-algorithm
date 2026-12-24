import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24160, 24161, 24162, 24163, 24164, 24165, 24166, 24167.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part192
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4697, by decide⟩, [3057, 9973, 4907], [true, false, false]⟩,
  ⟨⟨4698, by decide⟩, [3058, 9974, 4907], [true, false, false]⟩,
  ⟨⟨4699, by decide⟩, [9973, 5141, 9977], [true, true, true]⟩,
  ⟨⟨4700, by decide⟩, [9974, 5142, 9977], [true, true, true]⟩,
  ⟨⟨4701, by decide⟩, [9973, 5039, 9980], [true, true, true]⟩,
  ⟨⟨4702, by decide⟩, [2091, 10008, 5916], [true, false, false]⟩,
  ⟨⟨4703, by decide⟩, [2111, 10014, 5916], [true, false, false]⟩,
  ⟨⟨4704, by decide⟩, [2112, 10015, 5916], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part192
