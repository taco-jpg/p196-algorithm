import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22014, 22015, 22016, 22017, 22018, 22022, 22023, 22024.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part010
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2551, by decide⟩, [6058, 5782, 6061], [true, true, true]⟩,
  ⟨⟨2552, by decide⟩, [6058, 5905, 6062], [true, true, true]⟩,
  ⟨⟨2553, by decide⟩, [6058, 5141, 6063], [true, true, true]⟩,
  ⟨⟨2554, by decide⟩, [6059, 5142, 6063], [true, true, true]⟩,
  ⟨⟨2555, by decide⟩, [6058, 5039, 6066], [true, true, true]⟩,
  ⟨⟨2559, by decide⟩, [6071, 5905, 6074], [true, true, true]⟩,
  ⟨⟨2560, by decide⟩, [6067, 5019, 6075], [true, true, true]⟩,
  ⟨⟨2561, by decide⟩, [6071, 5039, 6075], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part010
