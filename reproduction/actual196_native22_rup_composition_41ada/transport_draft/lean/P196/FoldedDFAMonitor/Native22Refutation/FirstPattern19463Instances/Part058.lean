import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22526, 22528, 22529, 22531, 22532, 22533, 22534, 22535.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part058
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3063, by decide⟩, [7022, 5040, 7028], [true, true, true]⟩,
  ⟨⟨3065, by decide⟩, [7029, 5019, 7032], [true, true, true]⟩,
  ⟨⟨3066, by decide⟩, [7031, 5040, 7032], [true, true, true]⟩,
  ⟨⟨3068, by decide⟩, [7034, 5040, 7035], [true, true, true]⟩,
  ⟨⟨3069, by decide⟩, [3348, 7043, 4950], [true, false, false]⟩,
  ⟨⟨3070, by decide⟩, [3357, 7048, 4950], [true, false, false]⟩,
  ⟨⟨3071, by decide⟩, [3365, 7053, 4950], [true, false, false]⟩,
  ⟨⟨3072, by decide⟩, [3366, 7054, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part058
