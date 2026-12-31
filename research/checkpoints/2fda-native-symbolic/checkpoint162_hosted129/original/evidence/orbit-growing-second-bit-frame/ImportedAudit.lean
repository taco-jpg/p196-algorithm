import P196.Actual196EighteenFourThirteenGrowingRefinement

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196EighteenFourThirteenSecondBit
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196EighteenFourThirteenGrowingRefinement

example
    (t K v : Nat) (e : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (he : Canonical (orbit 196 t) e K)
    (old : NineThirteenNineGrowingFrame K v (columnSum e K)) :
    EighteenFourThirteenRefinedFrame t K v e :=
  Actual196EighteenFourThirteenGrowingRefinement.refine_eighteen_four_thirteen_growing_frame t K v e hK hv he old

example
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenFourThirteenRefinedFrame t K v e) :
    NineThirteenNineGrowingFrame K v (columnSum e K) :=
  Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_preserves t K v e h

example
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenFourThirteenRefinedFrame t K v e) :
    wordPrefix (columnSum e K) 6=[18,4,5,4,9,16+v] ∨
      EighteenThirteenFiveGrowingEarlierHistory t K v e :=
  Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_cases t K v e h

#check @Actual196EighteenFourThirteenGrowingRefinement.refine_eighteen_four_thirteen_growing_frame
#print axioms Actual196EighteenFourThirteenGrowingRefinement.refine_eighteen_four_thirteen_growing_frame
#check @Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_preserves
#print axioms Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_preserves
#check @Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_cases
#print axioms Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_cases

#check @Actual196EighteenFourThirteenGrowingRefinement.refine_eighteen_four_thirteen_growing_frame
#check @Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_preserves
#check @Actual196EighteenFourThirteenGrowingRefinement.eighteen_four_thirteen_refined_cases
