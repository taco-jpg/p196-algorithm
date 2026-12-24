import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22623, 22624, 22625, 22626, 22627, 22628, 22629, 22630.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part069
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3160, by decide⟩, [5063, 5019, 7206], [true, true, true]⟩,
  ⟨⟨3161, by decide⟩, [5071, 5039, 7206], [true, true, true]⟩,
  ⟨⟨3162, by decide⟩, [5072, 5040, 7206], [true, true, true]⟩,
  ⟨⟨3163, by decide⟩, [5074, 5141, 7207], [true, true, true]⟩,
  ⟨⟨3164, by decide⟩, [5075, 5142, 7207], [true, true, true]⟩,
  ⟨⟨3165, by decide⟩, [1651, 7208, 5047], [true, false, false]⟩,
  ⟨⟨3166, by decide⟩, [1668, 7214, 5047], [true, false, false]⟩,
  ⟨⟨3167, by decide⟩, [1671, 7216, 5047], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part069
