import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22477, 22478, 22479, 22480, 22482, 22483, 22484, 22485.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part052
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3014, by decide⟩, [6923, 5039, 6927], [true, true, true]⟩,
  ⟨⟨3015, by decide⟩, [1007, 6932, 4961], [true, false, false]⟩,
  ⟨⟨3016, by decide⟩, [1012, 6933, 4961], [true, false, false]⟩,
  ⟨⟨3017, by decide⟩, [6932, 5254, 6935], [true, true, true]⟩,
  ⟨⟨3019, by decide⟩, [6937, 5019, 6940], [true, true, true]⟩,
  ⟨⟨3020, by decide⟩, [6939, 5039, 6940], [true, true, true]⟩,
  ⟨⟨3021, by decide⟩, [1033, 6945, 4961], [true, false, false]⟩,
  ⟨⟨3022, by decide⟩, [1034, 6946, 4961], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part052
