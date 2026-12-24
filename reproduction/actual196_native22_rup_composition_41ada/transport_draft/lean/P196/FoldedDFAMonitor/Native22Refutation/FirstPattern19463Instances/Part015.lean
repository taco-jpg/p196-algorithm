import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22064, 22065, 22066, 22067, 22068, 22069, 22070, 22074.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part015
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2601, by decide⟩, [6151, 6038, 6156], [true, true, true]⟩,
  ⟨⟨2602, by decide⟩, [6151, 5905, 6157], [true, true, true]⟩,
  ⟨⟨2603, by decide⟩, [6151, 5621, 6158], [true, true, true]⟩,
  ⟨⟨2604, by decide⟩, [6151, 5141, 6159], [true, true, true]⟩,
  ⟨⟨2605, by decide⟩, [6152, 5142, 6159], [true, true, true]⟩,
  ⟨⟨2606, by decide⟩, [6151, 5039, 6162], [true, true, true]⟩,
  ⟨⟨2607, by decide⟩, [6152, 5040, 6162], [true, true, true]⟩,
  ⟨⟨2611, by decide⟩, [6167, 5905, 6170], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part015
