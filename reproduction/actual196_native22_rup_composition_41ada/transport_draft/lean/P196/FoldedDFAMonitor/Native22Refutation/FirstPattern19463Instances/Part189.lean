import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 24134, 24135, 24136, 24137, 24138, 24139, 24140, 24141.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part189
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨4671, by decide⟩, [2947, 9902, 4907], [true, false, false]⟩,
  ⟨⟨4672, by decide⟩, [9902, 5039, 9908], [true, true, true]⟩,
  ⟨⟨4673, by decide⟩, [2969, 9915, 4907], [true, false, false]⟩,
  ⟨⟨4674, by decide⟩, [2970, 9916, 4907], [true, false, false]⟩,
  ⟨⟨4675, by decide⟩, [9915, 5141, 9919], [true, true, true]⟩,
  ⟨⟨4676, by decide⟩, [9915, 5039, 9922], [true, true, true]⟩,
  ⟨⟨4677, by decide⟩, [9916, 5040, 9922], [true, true, true]⟩,
  ⟨⟨4678, by decide⟩, [2991, 9929, 4907], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part189
