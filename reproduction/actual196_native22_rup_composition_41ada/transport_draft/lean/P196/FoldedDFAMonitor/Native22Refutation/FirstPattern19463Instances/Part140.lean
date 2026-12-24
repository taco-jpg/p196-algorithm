import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23605, 23606, 23607, 23608, 23609, 23610, 23611, 23612.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part140
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4142, by decide⟩, [2446, 8849, 5496], [true, false, false]⟩,
  ⟨⟨4143, by decide⟩, [2454, 8853, 5496], [true, false, false]⟩,
  ⟨⟨4144, by decide⟩, [2455, 8854, 5496], [true, false, false]⟩,
  ⟨⟨4145, by decide⟩, [2463, 8859, 5496], [true, false, false]⟩,
  ⟨⟨4146, by decide⟩, [2464, 8860, 5496], [true, false, false]⟩,
  ⟨⟨4147, by decide⟩, [8859, 5905, 8862], [true, true, true]⟩,
  ⟨⟨4148, by decide⟩, [8859, 5141, 8863], [true, true, true]⟩,
  ⟨⟨4149, by decide⟩, [8860, 5142, 8863], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part140
