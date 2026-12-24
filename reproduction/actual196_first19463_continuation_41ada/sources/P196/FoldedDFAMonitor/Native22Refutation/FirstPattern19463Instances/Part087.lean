import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22857, 22858, 22859, 22860, 22861, 22862, 22863, 22864.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part087
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3394, by decide⟩, [5180, 6038, 7546], [true, true, true]⟩,
  ⟨⟨3395, by decide⟩, [5181, 6039, 7546], [true, true, true]⟩,
  ⟨⟨3396, by decide⟩, [5180, 5905, 7547], [true, true, true]⟩,
  ⟨⟨3397, by decide⟩, [5181, 5906, 7547], [true, true, true]⟩,
  ⟨⟨3398, by decide⟩, [5180, 5621, 7548], [true, true, true]⟩,
  ⟨⟨3399, by decide⟩, [5181, 5622, 7548], [true, true, true]⟩,
  ⟨⟨3400, by decide⟩, [5180, 5141, 7549], [true, true, true]⟩,
  ⟨⟨3401, by decide⟩, [5181, 5142, 7549], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part087
