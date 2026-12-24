import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22469, 22470, 22471, 22472, 22473, 22474, 22475, 22476.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part051
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3006, by decide⟩, [6912, 5142, 6915], [true, true, true]⟩,
  ⟨⟨3007, by decide⟩, [6910, 4932, 6917], [true, true, true]⟩,
  ⟨⟨3008, by decide⟩, [6911, 4933, 6917], [true, true, true]⟩,
  ⟨⟨3009, by decide⟩, [6912, 4934, 6917], [true, true, true]⟩,
  ⟨⟨3010, by decide⟩, [969, 6918, 4961], [true, false, false]⟩,
  ⟨⟨3011, by decide⟩, [989, 6923, 4961], [true, false, false]⟩,
  ⟨⟨3012, by decide⟩, [6923, 5905, 6924], [true, true, true]⟩,
  ⟨⟨3013, by decide⟩, [6918, 5019, 6927], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part051
