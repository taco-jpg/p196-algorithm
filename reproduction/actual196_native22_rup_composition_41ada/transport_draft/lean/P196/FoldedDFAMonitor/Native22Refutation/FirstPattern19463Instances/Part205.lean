import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27970, 27973, 27975, 27978, 27982, 27992, 27994, 27998.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part205
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨8507, by decide⟩, [3927, 5357, 5429], [true, true, true]⟩,
  ⟨⟨8510, by decide⟩, [4027, 5442, 5457], [true, true, true]⟩,
  ⟨⟨8512, by decide⟩, [4030, 5442, 5459], [true, true, true]⟩,
  ⟨⟨8515, by decide⟩, [4632, 5360, 5429], [true, true, true]⟩,
  ⟨⟨8519, by decide⟩, [11505, 899, 11923], [true, true, true]⟩,
  ⟨⟨8529, by decide⟩, [4390, 5359, 5429], [true, true, true]⟩,
  ⟨⟨8531, by decide⟩, [3194, 5354, 5429], [true, true, true]⟩,
  ⟨⟨8535, by decide⟩, [1061, 5430, 5448], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part205
