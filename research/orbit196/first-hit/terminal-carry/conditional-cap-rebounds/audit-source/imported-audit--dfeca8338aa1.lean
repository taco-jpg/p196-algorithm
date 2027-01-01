import P196.CapActualEightNineSixteenSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
open CapActualEightEightSelectedGrowingCorrelation
open CapActualEightNineSixteenSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,9,16,17]) : False := by
  exact @CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible t L d hL hd hp

#print CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible
#print axioms CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible

#check @CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen
example
    (t L deltaBit : Nat) (d : Nat → Nat) (hL : 5≤L) (hdeltaBit : deltaBit<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[17,9,13,16,9*deltaBit]) :
    SeventeenNineThirteenSourceFourteenHistory t L deltaBit d := by
  exact @CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen t L deltaBit d hL hdeltaBit hd hp

#print CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen
#print axioms CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen

#check @CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible
#check @CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen
