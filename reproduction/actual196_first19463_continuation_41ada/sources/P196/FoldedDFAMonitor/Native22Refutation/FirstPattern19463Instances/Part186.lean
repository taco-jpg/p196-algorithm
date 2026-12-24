import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24104, 24107, 24108, 24109, 24110, 24111, 24113, 24114.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part186
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4641, by decide⟩, [2763, 9781, 5720], [true, false, false]⟩,
  ⟨⟨4644, by decide⟩, [2773, 9800, 5720], [true, false, false]⟩,
  ⟨⟨4645, by decide⟩, [2784, 9804, 5720], [true, false, false]⟩,
  ⟨⟨4646, by decide⟩, [2793, 9809, 5720], [true, false, false]⟩,
  ⟨⟨4647, by decide⟩, [9800, 5019, 9815], [true, true, true]⟩,
  ⟨⟨4648, by decide⟩, [9809, 5039, 9815], [true, true, true]⟩,
  ⟨⟨4650, by decide⟩, [2806, 9825, 5720], [true, false, false]⟩,
  ⟨⟨4651, by decide⟩, [2807, 9826, 5720], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part186
