import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 30192, 30193, 30201, 30202, 30203, 30204, 30205, 30206.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part208
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨10729, by decide⟩, [11771, 3042, 11505], [true, true, true]⟩,
  ⟨⟨10730, by decide⟩, [11785, 4093, 11514], [true, true, true]⟩,
  ⟨⟨10738, by decide⟩, [5430, 1069, 5454], [true, true, true]⟩,
  ⟨⟨10739, by decide⟩, [5430, 1063, 5450], [true, true, true]⟩,
  ⟨⟨10740, by decide⟩, [5430, 1066, 5452], [true, true, true]⟩,
  ⟨⟨10741, by decide⟩, [5430, 1068, 5453], [true, true, true]⟩,
  ⟨⟨10742, by decide⟩, [4729, 5445, 5454], [true, true, true]⟩,
  ⟨⟨10743, by decide⟩, [4723, 5445, 5450], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part208
