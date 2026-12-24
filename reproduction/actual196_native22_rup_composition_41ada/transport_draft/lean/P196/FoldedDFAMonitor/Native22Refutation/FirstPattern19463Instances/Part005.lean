import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21863, 21864, 21865, 21866, 21867, 21868, 21869, 21870.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part005
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2400, by decide⟩, [5586, 5609, 5600], [true, false, false]⟩,
  ⟨⟨2401, by decide⟩, [5594, 5617, 5600], [true, false, false]⟩,
  ⟨⟨2402, by decide⟩, [5597, 5620, 5600], [true, false, false]⟩,
  ⟨⟨2403, by decide⟩, [5598, 5621, 5600], [true, false, false]⟩,
  ⟨⟨2404, by decide⟩, [5599, 5622, 5600], [true, false, false]⟩,
  ⟨⟨2405, by decide⟩, [4100, 5645, 5641], [true, false, false]⟩,
  ⟨⟨2406, by decide⟩, [4102, 5647, 5641], [true, false, false]⟩,
  ⟨⟨2407, by decide⟩, [4103, 5648, 5641], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part005
