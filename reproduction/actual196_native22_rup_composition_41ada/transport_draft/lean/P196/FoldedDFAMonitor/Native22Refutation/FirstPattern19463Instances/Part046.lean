import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 22429, 22430, 22431, 22432, 22433, 22434, 22435, 22436.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part046
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2966, by decide⟩, [6824, 5019, 6840], [true, true, true]⟩,
  ⟨⟨2967, by decide⟩, [6831, 5039, 6840], [true, true, true]⟩,
  ⟨⟨2968, by decide⟩, [6832, 5040, 6840], [true, true, true]⟩,
  ⟨⟨2969, by decide⟩, [748, 6851, 4982], [true, false, false]⟩,
  ⟨⟨2970, by decide⟩, [768, 6853, 4982], [true, false, false]⟩,
  ⟨⟨2971, by decide⟩, [769, 6854, 4982], [true, false, false]⟩,
  ⟨⟨2972, by decide⟩, [6851, 5019, 6855], [true, true, true]⟩,
  ⟨⟨2973, by decide⟩, [6853, 5039, 6855], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part046
