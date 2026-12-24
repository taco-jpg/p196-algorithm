import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23112, 23113, 23114, 23115, 23116, 23117, 23118, 23119.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part110
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3649, by decide⟩, [8061, 5019, 8076], [true, true, true]⟩,
  ⟨⟨3650, by decide⟩, [8068, 5039, 8076], [true, true, true]⟩,
  ⟨⟨3651, by decide⟩, [8069, 5040, 8076], [true, true, true]⟩,
  ⟨⟨3652, by decide⟩, [616, 8087, 5363], [true, false, false]⟩,
  ⟨⟨3653, by decide⟩, [636, 8092, 5363], [true, false, false]⟩,
  ⟨⟨3654, by decide⟩, [637, 8093, 5363], [true, false, false]⟩,
  ⟨⟨3655, by decide⟩, [8093, 5142, 8096], [true, true, true]⟩,
  ⟨⟨3656, by decide⟩, [8087, 5019, 8097], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part110
