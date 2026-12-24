import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 23215, 23228, 23230, 23231, 23235, 23250, 23251, 23255.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part118
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨3752, by decide⟩, [8196, 5142, 8198], [true, true, true]⟩,
  ⟨⟨3765, by decide⟩, [8218, 5019, 8220], [true, true, true]⟩,
  ⟨⟨3767, by decide⟩, [8222, 5039, 8223], [true, true, true]⟩,
  ⟨⟨3768, by decide⟩, [8234, 5040, 8235], [true, true, true]⟩,
  ⟨⟨3772, by decide⟩, [8242, 5040, 8243], [true, true, true]⟩,
  ⟨⟨3787, by decide⟩, [8256, 5141, 8259], [true, true, true]⟩,
  ⟨⟨3788, by decide⟩, [8257, 5142, 8259], [true, true, true]⟩,
  ⟨⟨3792, by decide⟩, [8266, 5905, 8269], [true, true, true]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part118
