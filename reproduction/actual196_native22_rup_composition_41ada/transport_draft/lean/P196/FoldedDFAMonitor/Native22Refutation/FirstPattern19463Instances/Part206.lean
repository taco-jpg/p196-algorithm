import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 27999, 28000, 28001, 28002, 28003, 28006, 28007, 28008.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part206
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨8536, by decide⟩, [1072, 5430, 5457], [true, true, true]⟩,
  ⟨⟨8537, by decide⟩, [1075, 5430, 5459], [true, true, true]⟩,
  ⟨⟨8538, by decide⟩, [4721, 5445, 5448], [true, true, true]⟩,
  ⟨⟨8539, by decide⟩, [4732, 5445, 5457], [true, true, true]⟩,
  ⟨⟨8540, by decide⟩, [4735, 5445, 5459], [true, true, true]⟩,
  ⟨⟨8543, by decide⟩, [4493, 5444, 5459], [true, true, true]⟩,
  ⟨⟨8544, by decide⟩, [4490, 5444, 5457], [true, true, true]⟩,
  ⟨⟨8545, by decide⟩, [4479, 5444, 5448], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part206
