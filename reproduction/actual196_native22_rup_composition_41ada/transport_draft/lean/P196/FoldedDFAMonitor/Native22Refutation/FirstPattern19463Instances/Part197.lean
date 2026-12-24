import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24201, 24202, 24203, 24204, 24205, 24206, 24207, 24208.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part197
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4738, by decide⟩, [10102, 5019, 10105], [true, true, true]⟩,
  ⟨⟨4739, by decide⟩, [10104, 5039, 10105], [true, true, true]⟩,
  ⟨⟨4740, by decide⟩, [2178, 10111, 5916], [true, false, false]⟩,
  ⟨⟨4741, by decide⟩, [10111, 5040, 10116], [true, true, true]⟩,
  ⟨⟨4742, by decide⟩, [2226, 10139, 5916], [true, false, false]⟩,
  ⟨⟨4743, by decide⟩, [2243, 10146, 5916], [true, false, false]⟩,
  ⟨⟨4744, by decide⟩, [2244, 10147, 5916], [true, false, false]⟩,
  ⟨⟨4745, by decide⟩, [10139, 5604, 10150], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part197
