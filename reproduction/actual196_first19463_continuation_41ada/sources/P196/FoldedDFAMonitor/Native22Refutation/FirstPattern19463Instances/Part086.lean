import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22849, 22850, 22851, 22852, 22853, 22854, 22855, 22856.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part086
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3386, by decide⟩, [7533, 5040, 7541], [true, true, true]⟩,
  ⟨⟨3387, by decide⟩, [5180, 6013, 7543], [true, true, true]⟩,
  ⟨⟨3388, by decide⟩, [5181, 6014, 7543], [true, true, true]⟩,
  ⟨⟨3389, by decide⟩, [5180, 5782, 7544], [true, true, true]⟩,
  ⟨⟨3390, by decide⟩, [5181, 5783, 7544], [true, true, true]⟩,
  ⟨⟨3391, by decide⟩, [5180, 5827, 7545], [true, true, true]⟩,
  ⟨⟨3392, by decide⟩, [5181, 5828, 7545], [true, true, true]⟩,
  ⟨⟨3393, by decide⟩, [5177, 6035, 7546], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part086
