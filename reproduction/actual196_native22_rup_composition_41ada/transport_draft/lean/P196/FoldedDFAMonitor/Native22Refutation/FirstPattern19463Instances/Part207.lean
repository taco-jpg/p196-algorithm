import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 30136, 30174, 30175, 30176, 30179, 30184, 30185, 30186.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part207
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨10673, by decide⟩, [5442, 4018, 5450], [true, true, true]⟩,
  ⟨⟨10711, by decide⟩, [11702, 3020, 11505], [true, true, true]⟩,
  ⟨⟨10712, by decide⟩, [11702, 3021, 11506], [true, true, true]⟩,
  ⟨⟨10713, by decide⟩, [11702, 3030, 11514], [true, true, true]⟩,
  ⟨⟨10716, by decide⟩, [11679, 1987, 11506], [true, true, true]⟩,
  ⟨⟨10721, by decide⟩, [11344, 2933, 11506], [true, true, true]⟩,
  ⟨⟨10722, by decide⟩, [11344, 2942, 11514], [true, true, true]⟩,
  ⟨⟨10723, by decide⟩, [11344, 2932, 11505], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part207
