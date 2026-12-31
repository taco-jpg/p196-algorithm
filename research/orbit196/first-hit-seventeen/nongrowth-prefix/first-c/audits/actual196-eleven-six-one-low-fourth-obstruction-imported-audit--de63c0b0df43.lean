import P196.Actual196ElevenSixOneLowFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneNineEightSmallFifthObstructions
open Actual196ElevenSixOneLowFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L a b c d E : Nat) (x : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hE : E=9 ∨ E=18) (hE9 : E=9 → d=0)
    (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[11,6+9*a,1+9*b,1+9*c,2+9*d,E]) :
    False := by
  exact Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible t L a b c d E x hL ha hb hc hd hE hE9 hx hp

#print Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible
#print axioms Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible
#check @Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible

#check @Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible
