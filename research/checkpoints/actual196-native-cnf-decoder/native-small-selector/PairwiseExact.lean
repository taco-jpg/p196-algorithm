import PairwiseMeaning
import Head3Exact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
theorem head3_global_exact (w : Word) : head3Observer.accepts w ↔ twoOutputs target3 w := by
  change Head3Data.min2.accepts w ↔ ∀ v, Link w v → ∀ z, Link v z → Head3Data.head3.accepts z
  exact Head3Data.second_selector_exact w
theorem pair_first_mask_iff (w : Word) :
    min2.final (pairDecode (pair11.run pair11.start w.pairs)).1 w.center = true ↔ twoOutputs head13 w := by
  rw [pair_run,pair_init]
  exact second_selector_exact w
theorem pair_second_mask_iff (w : Word) :
    head3Observer.final (pairDecode (pair11.run pair11.start w.pairs)).2 w.center = true ↔ twoOutputs target3 w := by
  rw [pair_run,pair_init]
  exact head3_global_exact w
#print axioms head3_global_exact
#print axioms pair_first_mask_iff
#print axioms pair_second_mask_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
