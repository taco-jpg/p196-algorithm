import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23073, 23074, 23075, 23076, 23078, 23079, 23081, 23086.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part106
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3610, by decide⟩, [7953, 5142, 7956], [true, true, true]⟩,
  ⟨⟨3611, by decide⟩, [7953, 5259, 7957], [true, true, true]⟩,
  ⟨⟨3612, by decide⟩, [7943, 5019, 7958], [true, true, true]⟩,
  ⟨⟨3613, by decide⟩, [7953, 5040, 7958], [true, true, true]⟩,
  ⟨⟨3615, by decide⟩, [7960, 5141, 7962], [true, true, true]⟩,
  ⟨⟨3616, by decide⟩, [7961, 5142, 7962], [true, true, true]⟩,
  ⟨⟨3618, by decide⟩, [7964, 5039, 7965], [true, true, true]⟩,
  ⟨⟨3623, by decide⟩, [7991, 5142, 7994], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part106
