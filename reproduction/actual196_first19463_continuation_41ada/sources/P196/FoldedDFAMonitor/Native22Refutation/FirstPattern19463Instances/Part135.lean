import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23518, 23524, 23537, 23538, 23556, 23557, 23558, 23559.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part135
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4055, by decide⟩, [8718, 5040, 8724], [true, true, true]⟩,
  ⟨⟨4061, by decide⟩, [8730, 5039, 8735], [true, true, true]⟩,
  ⟨⟨4074, by decide⟩, [8743, 5141, 8746], [true, true, true]⟩,
  ⟨⟨4075, by decide⟩, [8736, 5019, 8749], [true, true, true]⟩,
  ⟨⟨4093, by decide⟩, [8757, 5905, 8760], [true, true, true]⟩,
  ⟨⟨4094, by decide⟩, [8758, 5906, 8760], [true, true, true]⟩,
  ⟨⟨4095, by decide⟩, [8750, 5019, 8764], [true, true, true]⟩,
  ⟨⟨4096, by decide⟩, [2641, 8765, 5496], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part135
