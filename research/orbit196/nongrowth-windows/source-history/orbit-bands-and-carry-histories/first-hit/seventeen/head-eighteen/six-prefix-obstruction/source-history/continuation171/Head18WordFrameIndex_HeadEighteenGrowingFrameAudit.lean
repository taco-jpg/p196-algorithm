import P196.Actual196CommonSourceHeadEighteenGrowingFrame

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196CommonSourceHeadEighteenGrowingFrame

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (r q : Nat → Nat) (K L c d : Nat)
    (_ha : Admissible K r) (_hK : 6≤K) (_hKL : K+1=L)
    (_hg : DecimalDigits.carry r K=1)
    (_hmap : ∀ i, i<L → nextColumns r K i=q i)
    (_hc : c<2) (_hd : d<2) (_hcd : c+d≤1)
    (_hp : wordPrefix q 6=[9,12,10,12,6+9*c,2+9*d]),
  ∃ a b z v w n, HeadEighteenGrowingFrame K L c d r q a b z v w n :=
  Actual196CommonSourceHeadEighteenGrowingFrame.common_source_head_eighteen_growing_frame

#check Actual196CommonSourceHeadEighteenGrowingFrame.common_source_head_eighteen_growing_frame
#print axioms Actual196CommonSourceHeadEighteenGrowingFrame.common_source_head_eighteen_growing_frame
