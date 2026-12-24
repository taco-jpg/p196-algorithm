import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24168, 24169, 24170, 24171, 24172, 24173, 24174, 24175.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part193
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4705, by decide⟩, [10008, 5019, 10020], [true, true, true]⟩,
  ⟨⟨4706, by decide⟩, [10014, 5039, 10020], [true, true, true]⟩,
  ⟨⟨4707, by decide⟩, [10015, 5040, 10020], [true, true, true]⟩,
  ⟨⟨4708, by decide⟩, [2289, 10021, 5916], [true, false, false]⟩,
  ⟨⟨4709, by decide⟩, [2309, 10027, 5916], [true, false, false]⟩,
  ⟨⟨4710, by decide⟩, [2310, 10028, 5916], [true, false, false]⟩,
  ⟨⟨4711, by decide⟩, [10027, 5905, 10030], [true, true, true]⟩,
  ⟨⟨4712, by decide⟩, [10021, 5019, 10033], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part193
