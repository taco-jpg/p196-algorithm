import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21627, 21629, 21630, 21635, 21636, 21644, 21645, 21825.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part002
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2164, by decide⟩, [5354, 3202, 5436], [true, true, true]⟩,
  ⟨⟨2166, by decide⟩, [3935, 5357, 5436], [true, true, true]⟩,
  ⟨⟨2167, by decide⟩, [3936, 5357, 5437], [true, true, true]⟩,
  ⟨⟨2172, by decide⟩, [4398, 5359, 5436], [true, true, true]⟩,
  ⟨⟨2173, by decide⟩, [4399, 5359, 5437], [true, true, true]⟩,
  ⟨⟨2181, by decide⟩, [4640, 5360, 5436], [true, true, true]⟩,
  ⟨⟨2182, by decide⟩, [4641, 5360, 5437], [true, true, true]⟩,
  ⟨⟨2362, by decide⟩, [5478, 5254, 5484], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part002
