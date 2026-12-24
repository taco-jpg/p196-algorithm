import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23633, 23634, 23636, 23637, 23638, 23640, 23641, 23642.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part143
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4170, by decide⟩, [8902, 5039, 8904], [true, true, true]⟩,
  ⟨⟨4171, by decide⟩, [8903, 5040, 8904], [true, true, true]⟩,
  ⟨⟨4173, by decide⟩, [5541, 5141, 8913], [true, true, true]⟩,
  ⟨⟨4174, by decide⟩, [5542, 5142, 8913], [true, true, true]⟩,
  ⟨⟨4175, by decide⟩, [5542, 5040, 8915], [true, true, true]⟩,
  ⟨⟨4177, by decide⟩, [8916, 5019, 8918], [true, true, true]⟩,
  ⟨⟨4178, by decide⟩, [5564, 5293, 8919], [true, true, true]⟩,
  ⟨⟨4179, by decide⟩, [5563, 5039, 8920], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part143
