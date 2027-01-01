import P196.Actual196FifteenNineTwelveSixIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196FifteenNineTwelveSixIncoming
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveSixIncoming.actual_fifteen_nine_twelve_six_history
example
    (t L w : Nat) (d : Nat → Nat) (hL : 7≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5+9*w,10,9]) :
    FifteenNineTwelveSixActualHistory t L w d := by
  exact @Actual196FifteenNineTwelveSixIncoming.actual_fifteen_nine_twelve_six_history t L w d hL hw hd hp
#print axioms Actual196FifteenNineTwelveSixIncoming.actual_fifteen_nine_twelve_six_history

#check @Actual196FifteenNineTwelveSixIncoming.actual_fifteen_nine_twelve_six_history
