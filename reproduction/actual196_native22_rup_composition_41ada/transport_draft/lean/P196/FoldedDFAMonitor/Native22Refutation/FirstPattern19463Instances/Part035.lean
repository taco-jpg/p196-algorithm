import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22301, 22302, 22303, 22305, 22306, 22307, 22309, 22310.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part035
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2838, by decide⟩, [6612, 5142, 6616], [true, true, true]⟩,
  ⟨⟨2839, by decide⟩, [6611, 5039, 6619], [true, true, true]⟩,
  ⟨⟨2840, by decide⟩, [6612, 5040, 6619], [true, true, true]⟩,
  ⟨⟨2842, by decide⟩, [6620, 5019, 6624], [true, true, true]⟩,
  ⟨⟨2843, by decide⟩, [6622, 5039, 6624], [true, true, true]⟩,
  ⟨⟨2844, by decide⟩, [6623, 5040, 6624], [true, true, true]⟩,
  ⟨⟨2846, by decide⟩, [6626, 5039, 6628], [true, true, true]⟩,
  ⟨⟨2847, by decide⟩, [6627, 5040, 6628], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part035
