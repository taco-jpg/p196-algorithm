import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21984, 21985, 21986, 21987, 21988, 21990, 21991, 21992.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part007
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2521, by decide⟩, [5686, 5019, 5707], [true, false, false]⟩,
  ⟨⟨2522, by decide⟩, [5705, 5039, 5707], [true, false, false]⟩,
  ⟨⟨2523, by decide⟩, [5706, 5040, 5707], [true, false, false]⟩,
  ⟨⟨2524, by decide⟩, [2881, 5737, 5720], [true, false, false]⟩,
  ⟨⟨2525, by decide⟩, [2882, 5738, 5720], [true, false, false]⟩,
  ⟨⟨2527, by decide⟩, [5749, 5772, 5761], [true, false, false]⟩,
  ⟨⟨2528, by decide⟩, [5755, 5778, 5761], [true, false, false]⟩,
  ⟨⟨2529, by decide⟩, [5758, 5781, 5761], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part007
