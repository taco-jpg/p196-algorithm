import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22199, 22202, 22203, 22204, 22205, 22206, 22207, 22208.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part027
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2736, by decide⟩, [6410, 6019, 6413], [true, true, true]⟩,
  ⟨⟨2739, by decide⟩, [6419, 5141, 6421], [true, true, true]⟩,
  ⟨⟨2740, by decide⟩, [6424, 5141, 6426], [true, true, true]⟩,
  ⟨⟨2741, by decide⟩, [6425, 5142, 6426], [true, true, true]⟩,
  ⟨⟨2742, by decide⟩, [6423, 5019, 6427], [true, true, true]⟩,
  ⟨⟨2743, by decide⟩, [3480, 6430, 4950], [true, false, false]⟩,
  ⟨⟨2744, by decide⟩, [3488, 6436, 4950], [true, false, false]⟩,
  ⟨⟨2745, by decide⟩, [3489, 6437, 4950], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part027
