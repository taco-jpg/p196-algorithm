import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21552, 21554, 21555, 21556, 21557, 21558, 21559, 21560.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part001
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2089, by decide⟩, [5181, 4756, 5199], [true, true, true]⟩,
  ⟨⟨2091, by decide⟩, [5182, 5019, 5204], [true, false, false]⟩,
  ⟨⟨2092, by decide⟩, [5202, 5039, 5204], [true, false, false]⟩,
  ⟨⟨2093, by decide⟩, [5203, 5040, 5204], [true, false, false]⟩,
  ⟨⟨2094, by decide⟩, [3125, 5227, 5219], [true, false, false]⟩,
  ⟨⟨2095, by decide⟩, [3126, 5228, 5219], [true, false, false]⟩,
  ⟨⟨2096, by decide⟩, [3128, 5229, 5219], [true, false, false]⟩,
  ⟨⟨2097, by decide⟩, [3145, 5236, 5219], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part001
