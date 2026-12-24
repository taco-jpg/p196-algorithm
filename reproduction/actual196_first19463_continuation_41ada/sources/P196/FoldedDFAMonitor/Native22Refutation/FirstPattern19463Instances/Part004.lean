import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21835, 21836, 21837, 21838, 21839, 21840, 21860, 21862.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part004
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2372, by decide⟩, [2492, 5531, 5496], [true, false, false]⟩,
  ⟨⟨2373, by decide⟩, [2498, 5535, 5496], [true, false, false]⟩,
  ⟨⟨2374, by decide⟩, [2499, 5536, 5496], [true, false, false]⟩,
  ⟨⟨2375, by decide⟩, [2501, 5538, 5496], [true, false, false]⟩,
  ⟨⟨2376, by decide⟩, [2507, 5541, 5496], [true, false, false]⟩,
  ⟨⟨2377, by decide⟩, [2508, 5542, 5496], [true, false, false]⟩,
  ⟨⟨2397, by decide⟩, [5576, 5142, 5577], [true, false, false]⟩,
  ⟨⟨2399, by decide⟩, [5581, 5604, 5600], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part004
