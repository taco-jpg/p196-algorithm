import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23104, 23105, 23106, 23107, 23108, 23109, 23110, 23111.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part109
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3641, by decide⟩, [8035, 5019, 8049], [true, true, true]⟩,
  ⟨⟨3642, by decide⟩, [8042, 5039, 8049], [true, true, true]⟩,
  ⟨⟨3643, by decide⟩, [8043, 5040, 8049], [true, true, true]⟩,
  ⟨⟨3644, by decide⟩, [572, 8061, 5363], [true, false, false]⟩,
  ⟨⟨3645, by decide⟩, [592, 8068, 5363], [true, false, false]⟩,
  ⟨⟨3646, by decide⟩, [593, 8069, 5363], [true, false, false]⟩,
  ⟨⟨3647, by decide⟩, [8069, 5783, 8071], [true, true, true]⟩,
  ⟨⟨3648, by decide⟩, [8069, 5142, 8073], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part109
