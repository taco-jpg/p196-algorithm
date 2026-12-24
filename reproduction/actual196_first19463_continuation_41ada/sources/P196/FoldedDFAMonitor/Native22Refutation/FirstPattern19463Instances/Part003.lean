import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21826, 21827, 21829, 21830, 21831, 21832, 21833, 21834.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part003
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2363, by decide⟩, [5482, 5258, 5484], [true, false, false]⟩,
  ⟨⟨2364, by decide⟩, [5483, 5259, 5484], [true, false, false]⟩,
  ⟨⟨2366, by decide⟩, [2635, 5523, 5496], [true, false, false]⟩,
  ⟨⟨2367, by decide⟩, [2639, 5527, 5496], [true, false, false]⟩,
  ⟨⟨2368, by decide⟩, [2640, 5528, 5496], [true, false, false]⟩,
  ⟨⟨2369, by decide⟩, [5527, 5141, 5529], [true, false, false]⟩,
  ⟨⟨2370, by decide⟩, [5528, 5142, 5529], [true, false, false]⟩,
  ⟨⟨2371, by decide⟩, [2490, 5530, 5496], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part003
