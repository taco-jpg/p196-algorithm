import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22329, 22330, 22332, 22333, 22341, 22342, 22343, 22344.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part038
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2866, by decide⟩, [6664, 5039, 6666], [true, true, true]⟩,
  ⟨⟨2867, by decide⟩, [6665, 5040, 6666], [true, true, true]⟩,
  ⟨⟨2869, by decide⟩, [6668, 5141, 6670], [true, true, true]⟩,
  ⟨⟨2870, by decide⟩, [6669, 5142, 6670], [true, true, true]⟩,
  ⟨⟨2878, by decide⟩, [6675, 5141, 6677], [true, true, true]⟩,
  ⟨⟨2879, by decide⟩, [6676, 5142, 6677], [true, true, true]⟩,
  ⟨⟨2880, by decide⟩, [6671, 4922, 6678], [true, true, true]⟩,
  ⟨⟨2881, by decide⟩, [6675, 5039, 6679], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part038
