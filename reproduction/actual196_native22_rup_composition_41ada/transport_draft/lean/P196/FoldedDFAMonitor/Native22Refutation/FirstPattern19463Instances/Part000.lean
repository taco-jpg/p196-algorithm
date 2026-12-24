import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21432, 21433, 21434, 21435, 21452, 21470, 21492, 21534.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part000
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨1969, by decide⟩, [1629, 5063, 5047], [true, false, false]⟩,
  ⟨⟨1970, by decide⟩, [1640, 5066, 5047], [true, false, false]⟩,
  ⟨⟨1971, by decide⟩, [1649, 5071, 5047], [true, false, false]⟩,
  ⟨⟨1972, by decide⟩, [1650, 5072, 5047], [true, false, false]⟩,
  ⟨⟨1989, by decide⟩, [5162, 633, 5199], [true, true, true]⟩,
  ⟨⟨2007, by decide⟩, [5163, 831, 5199], [true, true, true]⟩,
  ⟨⟨2029, by decide⟩, [5166, 1712, 5199], [true, true, true]⟩,
  ⟨⟨2071, by decide⟩, [5180, 4514, 5199], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part000
