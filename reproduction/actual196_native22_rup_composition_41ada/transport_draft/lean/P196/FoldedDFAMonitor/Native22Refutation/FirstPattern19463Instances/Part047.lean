import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22437, 22438, 22439, 22440, 22441, 22442, 22443, 22444.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part047
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2974, by decide⟩, [6854, 5040, 6855], [true, true, true]⟩,
  ⟨⟨2975, by decide⟩, [834, 6857, 4982], [true, false, false]⟩,
  ⟨⟨2976, by decide⟩, [835, 6858, 4982], [true, false, false]⟩,
  ⟨⟨2977, by decide⟩, [6857, 5039, 6859], [true, true, true]⟩,
  ⟨⟨2978, by decide⟩, [6858, 5040, 6859], [true, true, true]⟩,
  ⟨⟨2979, by decide⟩, [1189, 6860, 4961], [true, false, false]⟩,
  ⟨⟨2980, by decide⟩, [1206, 6865, 4961], [true, false, false]⟩,
  ⟨⟨2981, by decide⟩, [1209, 6867, 4961], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part047
