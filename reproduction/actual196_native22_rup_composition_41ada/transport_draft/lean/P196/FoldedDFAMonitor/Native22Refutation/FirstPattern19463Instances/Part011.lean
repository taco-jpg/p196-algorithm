import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22025, 22027, 22028, 22030, 22031, 22034, 22035, 22036.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part011
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2562, by decide⟩, [6072, 5040, 6075], [true, true, true]⟩,
  ⟨⟨2564, by decide⟩, [6077, 5141, 6079], [true, true, true]⟩,
  ⟨⟨2565, by decide⟩, [6078, 5142, 6079], [true, true, true]⟩,
  ⟨⟨2567, by decide⟩, [6081, 5039, 6083], [true, true, true]⟩,
  ⟨⟨2568, by decide⟩, [6082, 5040, 6083], [true, true, true]⟩,
  ⟨⟨2571, by decide⟩, [6087, 5142, 6088], [true, true, true]⟩,
  ⟨⟨2572, by decide⟩, [6086, 5258, 6089], [true, true, true]⟩,
  ⟨⟨2573, by decide⟩, [6087, 5259, 6089], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part011
