import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22239, 22240, 22241, 22242, 22243, 22244, 22245, 22246.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part031
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2776, by decide⟩, [6522, 5622, 6526], [true, true, true]⟩,
  ⟨⟨2777, by decide⟩, [6521, 5141, 6527], [true, true, true]⟩,
  ⟨⟨2778, by decide⟩, [6522, 5142, 6527], [true, true, true]⟩,
  ⟨⟨2779, by decide⟩, [6521, 5258, 6528], [true, true, true]⟩,
  ⟨⟨2780, by decide⟩, [6522, 5259, 6528], [true, true, true]⟩,
  ⟨⟨2781, by decide⟩, [6521, 4933, 6529], [true, true, true]⟩,
  ⟨⟨2782, by decide⟩, [6521, 5039, 6530], [true, true, true]⟩,
  ⟨⟨2783, by decide⟩, [6522, 5040, 6530], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part031
