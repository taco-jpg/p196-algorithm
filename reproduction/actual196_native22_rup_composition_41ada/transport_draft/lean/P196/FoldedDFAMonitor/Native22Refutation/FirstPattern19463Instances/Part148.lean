import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23690, 23691, 23692, 23693, 23694, 23695, 23696, 23698.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part148
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4227, by decide⟩, [2596, 9009, 5496], [true, false, false]⟩,
  ⟨⟨4228, by decide⟩, [9008, 5905, 9011], [true, true, true]⟩,
  ⟨⟨4229, by decide⟩, [9009, 5906, 9011], [true, true, true]⟩,
  ⟨⟨4230, by decide⟩, [9008, 5141, 9012], [true, true, true]⟩,
  ⟨⟨4231, by decide⟩, [9009, 5142, 9012], [true, true, true]⟩,
  ⟨⟨4232, by decide⟩, [9009, 5259, 9013], [true, true, true]⟩,
  ⟨⟨4233, by decide⟩, [9008, 5039, 9015], [true, true, true]⟩,
  ⟨⟨4235, by decide⟩, [9016, 5019, 9020], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part148
