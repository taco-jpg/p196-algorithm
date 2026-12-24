import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23301, 23306, 23307, 23308, 23309, 23310, 23311, 23312.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part121
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3838, by decide⟩, [8338, 5142, 8340], [true, true, true]⟩,
  ⟨⟨3843, by decide⟩, [5360, 6014, 8360], [true, true, true]⟩,
  ⟨⟨3844, by decide⟩, [5359, 5905, 8361], [true, true, true]⟩,
  ⟨⟨3845, by decide⟩, [5360, 5906, 8361], [true, true, true]⟩,
  ⟨⟨3846, by decide⟩, [5359, 5621, 8362], [true, true, true]⟩,
  ⟨⟨3847, by decide⟩, [5359, 5141, 8363], [true, true, true]⟩,
  ⟨⟨3848, by decide⟩, [5360, 5142, 8363], [true, true, true]⟩,
  ⟨⟨3849, by decide⟩, [5359, 5258, 8364], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part121
