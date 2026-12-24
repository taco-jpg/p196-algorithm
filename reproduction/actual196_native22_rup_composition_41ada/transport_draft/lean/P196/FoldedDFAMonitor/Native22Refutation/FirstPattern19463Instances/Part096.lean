import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22934, 22935, 22936, 22937, 22938, 22939, 22940, 22941.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part096
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3471, by decide⟩, [1871, 7732, 5301], [true, false, false]⟩,
  ⟨⟨3472, by decide⟩, [1891, 7739, 5301], [true, false, false]⟩,
  ⟨⟨3473, by decide⟩, [1892, 7740, 5301], [true, false, false]⟩,
  ⟨⟨3474, by decide⟩, [7732, 5019, 7746], [true, true, true]⟩,
  ⟨⟨3475, by decide⟩, [7739, 5039, 7746], [true, true, true]⟩,
  ⟨⟨3476, by decide⟩, [7740, 5040, 7746], [true, true, true]⟩,
  ⟨⟨3477, by decide⟩, [1915, 7753, 5301], [true, false, false]⟩,
  ⟨⟨3478, by decide⟩, [1935, 7760, 5301], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part096
