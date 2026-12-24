import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22098, 22099, 22100, 22102, 22103, 22104, 22107, 22108.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part018
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2635, by decide⟩, [3409, 6218, 4950], [true, false, false]⟩,
  ⟨⟨2636, by decide⟩, [6218, 5621, 6221], [true, true, true]⟩,
  ⟨⟨2637, by decide⟩, [6218, 5039, 6225], [true, true, true]⟩,
  ⟨⟨2639, by decide⟩, [6226, 5019, 6230], [true, true, true]⟩,
  ⟨⟨2640, by decide⟩, [6228, 5039, 6230], [true, true, true]⟩,
  ⟨⟨2641, by decide⟩, [6229, 5040, 6230], [true, true, true]⟩,
  ⟨⟨2644, by decide⟩, [6239, 5019, 6246], [true, true, true]⟩,
  ⟨⟨2645, by decide⟩, [6243, 5039, 6246], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part018
