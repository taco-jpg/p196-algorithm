import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24115, 24116, 24118, 24119, 24121, 24122, 24123, 24124.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part187
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4652, by decide⟩, [2815, 9831, 5720], [true, false, false]⟩,
  ⟨⟨4653, by decide⟩, [9831, 5039, 9837], [true, true, true]⟩,
  ⟨⟨4655, by decide⟩, [9839, 5141, 9841], [true, true, true]⟩,
  ⟨⟨4656, by decide⟩, [9840, 5142, 9841], [true, true, true]⟩,
  ⟨⟨4658, by decide⟩, [2850, 9865, 5720], [true, false, false]⟩,
  ⟨⟨4659, by decide⟩, [2859, 9870, 5720], [true, false, false]⟩,
  ⟨⟨4660, by decide⟩, [2860, 9871, 5720], [true, false, false]⟩,
  ⟨⟨4661, by decide⟩, [9870, 5782, 9873], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part187
