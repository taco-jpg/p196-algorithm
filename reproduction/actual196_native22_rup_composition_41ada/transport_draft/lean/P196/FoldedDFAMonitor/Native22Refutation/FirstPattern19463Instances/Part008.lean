import P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Core

/-! Exact selected saved IDs: 21993, 21994, 21996, 21997, 21998, 21999, 22000, 22001.
Existing owned intervals and accepted original bindings are excluded.
This checks only literal correspondence, with no SAT or RUP execution. -/
namespace Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part008
open Std.Sat SavedLocalBindings
open Pattern24507Instances (SavedInstance instanceIndices)
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def instances : List SavedInstance := [
  ⟨⟨2530, by decide⟩, [5759, 5782, 5761], [true, false, false]⟩,
  ⟨⟨2531, by decide⟩, [5760, 5783, 5761], [true, false, false]⟩,
  ⟨⟨2533, by decide⟩, [5785, 5808, 5806], [true, false, false]⟩,
  ⟨⟨2534, by decide⟩, [5794, 5817, 5806], [true, false, false]⟩,
  ⟨⟨2535, by decide⟩, [5800, 5823, 5806], [true, false, false]⟩,
  ⟨⟨2536, by decide⟩, [5803, 5826, 5806], [true, false, false]⟩,
  ⟨⟨2537, by decide⟩, [5804, 5827, 5806], [true, false, false]⟩,
  ⟨⟨2538, by decide⟩, [5805, 5828, 5806], [true, false, false]⟩]

theorem bindings_checked : checkInstances instances = true := by
  decide +kernel

theorem local_claims :
    ∀ j ∈ instanceIndices instances, CNF.Unsat (localFormula j) :=
  checked_indices_unsat instances bindings_checked

#print axioms bindings_checked
#print axioms local_claims
end Agent104.DFASafety.Native22Refutation.FirstPattern19463Instances.Part008
