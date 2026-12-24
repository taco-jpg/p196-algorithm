import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22510, 22511, 22512, 22513, 22514, 22515, 22516, 22517.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part056
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3047, by decide⟩, [1123, 6997, 4961], [true, false, false]⟩,
  ⟨⟨3048, by decide⟩, [1143, 7003, 4961], [true, false, false]⟩,
  ⟨⟨3049, by decide⟩, [1144, 7004, 4961], [true, false, false]⟩,
  ⟨⟨3050, by decide⟩, [7004, 5906, 7005], [true, true, true]⟩,
  ⟨⟨3051, by decide⟩, [7003, 5141, 7006], [true, true, true]⟩,
  ⟨⟨3052, by decide⟩, [7004, 5142, 7006], [true, true, true]⟩,
  ⟨⟨3053, by decide⟩, [7004, 5259, 7007], [true, true, true]⟩,
  ⟨⟨3054, by decide⟩, [6997, 5019, 7009], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part056
