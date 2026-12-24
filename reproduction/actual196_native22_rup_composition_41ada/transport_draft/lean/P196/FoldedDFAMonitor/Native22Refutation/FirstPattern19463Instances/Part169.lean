import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23916, 23917, 23918, 23919, 23920, 23921, 23922, 23923.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part169
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4453, by decide⟩, [4030, 9455, 5641], [true, false, false]⟩,
  ⟨⟨4454, by decide⟩, [4032, 9457, 5641], [true, false, false]⟩,
  ⟨⟨4455, by decide⟩, [4033, 9458, 5641], [true, false, false]⟩,
  ⟨⟨4456, by decide⟩, [9458, 5906, 9459], [true, true, true]⟩,
  ⟨⟨4457, by decide⟩, [9458, 5622, 9460], [true, true, true]⟩,
  ⟨⟨4458, by decide⟩, [9457, 5141, 9461], [true, true, true]⟩,
  ⟨⟨4459, by decide⟩, [9458, 5142, 9461], [true, true, true]⟩,
  ⟨⟨4460, by decide⟩, [9457, 5039, 9464], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part169
