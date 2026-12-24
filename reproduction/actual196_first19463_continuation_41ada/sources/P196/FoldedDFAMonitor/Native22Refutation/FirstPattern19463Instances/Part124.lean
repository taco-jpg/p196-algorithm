import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23343, 23344, 23345, 23347, 23349, 23350, 23351, 23354.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part124
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3880, by decide⟩, [8427, 5783, 8428], [true, true, true]⟩,
  ⟨⟨3881, by decide⟩, [8426, 5039, 8431], [true, true, true]⟩,
  ⟨⟨3882, by decide⟩, [8427, 5040, 8431], [true, true, true]⟩,
  ⟨⟨3884, by decide⟩, [8433, 5019, 8435], [true, true, true]⟩,
  ⟨⟨3886, by decide⟩, [8439, 5019, 8442], [true, true, true]⟩,
  ⟨⟨3887, by decide⟩, [8441, 5039, 8442], [true, true, true]⟩,
  ⟨⟨3888, by decide⟩, [8446, 5622, 8447], [true, true, true]⟩,
  ⟨⟨3891, by decide⟩, [8448, 5019, 8454], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part124
