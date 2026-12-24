import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22269, 22275, 22280, 22281, 22282, 22290, 22291, 22292.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part033
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2806, by decide⟩, [6558, 5141, 6559], [true, true, true]⟩,
  ⟨⟨2812, by decide⟩, [6567, 5039, 6572], [true, true, true]⟩,
  ⟨⟨2817, by decide⟩, [6578, 5142, 6580], [true, true, true]⟩,
  ⟨⟨2818, by decide⟩, [6573, 5019, 6581], [true, true, true]⟩,
  ⟨⟨2819, by decide⟩, [6577, 5039, 6581], [true, true, true]⟩,
  ⟨⟨2827, by decide⟩, [6593, 5141, 6596], [true, true, true]⟩,
  ⟨⟨2828, by decide⟩, [6594, 5142, 6596], [true, true, true]⟩,
  ⟨⟨2829, by decide⟩, [6594, 5259, 6597], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part033
