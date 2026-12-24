import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23873, 23875, 23876, 23881, 23882, 23883, 23884, 23885.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part165
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4410, by decide⟩, [9362, 5142, 9363], [true, true, true]⟩,
  ⟨⟨4412, by decide⟩, [9365, 5039, 9367], [true, true, true]⟩,
  ⟨⟨4413, by decide⟩, [9366, 5040, 9367], [true, true, true]⟩,
  ⟨⟨4418, by decide⟩, [9370, 5019, 9376], [true, true, true]⟩,
  ⟨⟨4419, by decide⟩, [3971, 9380, 5641], [true, false, false]⟩,
  ⟨⟨4420, by decide⟩, [3979, 9384, 5641], [true, false, false]⟩,
  ⟨⟨4421, by decide⟩, [3980, 9385, 5641], [true, false, false]⟩,
  ⟨⟨4422, by decide⟩, [3988, 9390, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part165
