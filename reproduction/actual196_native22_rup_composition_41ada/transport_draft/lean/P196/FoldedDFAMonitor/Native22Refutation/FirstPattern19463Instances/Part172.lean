import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23963, 23964, 23965, 23966, 23967, 23968, 23969, 23970.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part172
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4500, by decide⟩, [4039, 9513, 5641], [true, false, false]⟩,
  ⟨⟨4501, by decide⟩, [4045, 9517, 5641], [true, false, false]⟩,
  ⟨⟨4502, by decide⟩, [4046, 9518, 5641], [true, false, false]⟩,
  ⟨⟨4503, by decide⟩, [4054, 9523, 5641], [true, false, false]⟩,
  ⟨⟨4504, by decide⟩, [4055, 9524, 5641], [true, false, false]⟩,
  ⟨⟨4505, by decide⟩, [9523, 5782, 9526], [true, true, true]⟩,
  ⟨⟨4506, by decide⟩, [9523, 5905, 9527], [true, true, true]⟩,
  ⟨⟨4507, by decide⟩, [9523, 5141, 9528], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part172
