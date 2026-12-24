import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23924, 23931, 23932, 23933, 23935, 23936, 23938, 23939.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part170
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4461, by decide⟩, [9458, 5040, 9464], [true, true, true]⟩,
  ⟨⟨4468, by decide⟩, [9473, 5019, 9477], [true, true, true]⟩,
  ⟨⟨4469, by decide⟩, [9475, 5039, 9477], [true, true, true]⟩,
  ⟨⟨4470, by decide⟩, [9476, 5040, 9477], [true, true, true]⟩,
  ⟨⟨4472, by decide⟩, [9479, 5141, 9481], [true, true, true]⟩,
  ⟨⟨4473, by decide⟩, [9480, 5142, 9481], [true, true, true]⟩,
  ⟨⟨4475, by decide⟩, [9483, 5039, 9485], [true, true, true]⟩,
  ⟨⟨4476, by decide⟩, [9484, 5040, 9485], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part170
