import Lean
import P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.FiveThirteenShiftedExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (k W b c : Nat) (d : Nat → Nat) (hW : 7 ≤ W)
    (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [11,7,5+9*b,3+9*c]) :
    False :=
  P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_eleven_seven_shifted_impossible k W b c d hW hb hc hcanon hprefix

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [2,9,12,8]) :
    False :=
  P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_two_nine_twelve_eight_impossible k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_eleven_seven_shifted_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_two_nine_twelve_eight_impossible
