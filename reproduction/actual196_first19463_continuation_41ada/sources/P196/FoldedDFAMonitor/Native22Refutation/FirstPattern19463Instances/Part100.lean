import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22978, 22979, 22981, 22982, 22983, 22986, 22987, 22988.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part100
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3515, by decide⟩, [7821, 5039, 7826], [true, true, true]⟩,
  ⟨⟨3516, by decide⟩, [7822, 5040, 7826], [true, true, true]⟩,
  ⟨⟨3518, by decide⟩, [7827, 5019, 7831], [true, true, true]⟩,
  ⟨⟨3519, by decide⟩, [7829, 5039, 7831], [true, true, true]⟩,
  ⟨⟨3520, by decide⟩, [7830, 5040, 7831], [true, true, true]⟩,
  ⟨⟨3523, by decide⟩, [7832, 5604, 7836], [true, true, true]⟩,
  ⟨⟨3524, by decide⟩, [7834, 5141, 7837], [true, true, true]⟩,
  ⟨⟨3525, by decide⟩, [7835, 5142, 7837], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part100
