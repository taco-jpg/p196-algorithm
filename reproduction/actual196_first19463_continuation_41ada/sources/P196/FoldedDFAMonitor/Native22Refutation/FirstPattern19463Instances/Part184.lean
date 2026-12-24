import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24085, 24086, 24087, 24088, 24089, 24090, 24091, 24092.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part184
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4622, by decide⟩, [2745, 9748, 5720], [true, false, false]⟩,
  ⟨⟨4623, by decide⟩, [2747, 9749, 5720], [true, false, false]⟩,
  ⟨⟨4624, by decide⟩, [2749, 9751, 5720], [true, false, false]⟩,
  ⟨⟨4625, by decide⟩, [2750, 9752, 5720], [true, false, false]⟩,
  ⟨⟨4626, by decide⟩, [9748, 5617, 9755], [true, true, true]⟩,
  ⟨⟨4627, by decide⟩, [9748, 5254, 9756], [true, true, true]⟩,
  ⟨⟨4628, by decide⟩, [9751, 5039, 9758], [true, true, true]⟩,
  ⟨⟨4629, by decide⟩, [9752, 5040, 9758], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part184
