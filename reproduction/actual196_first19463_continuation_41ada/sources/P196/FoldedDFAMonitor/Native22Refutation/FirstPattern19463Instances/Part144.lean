import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23643, 23644, 23645, 23646, 23647, 23648, 23649, 23650.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part144
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4180, by decide⟩, [5564, 5040, 8920], [true, true, true]⟩,
  ⟨⟨4181, by decide⟩, [2512, 8924, 5496], [true, false, false]⟩,
  ⟨⟨4182, by decide⟩, [2514, 8925, 5496], [true, false, false]⟩,
  ⟨⟨4183, by decide⟩, [2517, 8926, 5496], [true, false, false]⟩,
  ⟨⟨4184, by decide⟩, [2520, 8929, 5496], [true, false, false]⟩,
  ⟨⟨4185, by decide⟩, [2529, 8934, 5496], [true, false, false]⟩,
  ⟨⟨4186, by decide⟩, [2530, 8935, 5496], [true, false, false]⟩,
  ⟨⟨4187, by decide⟩, [8934, 5141, 8937], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part144
