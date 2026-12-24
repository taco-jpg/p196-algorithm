import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23680, 23682, 23683, 23685, 23686, 23687, 23688, 23689.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part147
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4217, by decide⟩, [8975, 5040, 8981], [true, true, true]⟩,
  ⟨⟨4219, by decide⟩, [8982, 5019, 8985], [true, true, true]⟩,
  ⟨⟨4220, by decide⟩, [8984, 5040, 8985], [true, true, true]⟩,
  ⟨⟨4222, by decide⟩, [8987, 5141, 8989], [true, true, true]⟩,
  ⟨⟨4223, by decide⟩, [8988, 5142, 8989], [true, true, true]⟩,
  ⟨⟨4224, by decide⟩, [2578, 8999, 5496], [true, false, false]⟩,
  ⟨⟨4225, by decide⟩, [2587, 9003, 5496], [true, false, false]⟩,
  ⟨⟨4226, by decide⟩, [2595, 9008, 5496], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part147
