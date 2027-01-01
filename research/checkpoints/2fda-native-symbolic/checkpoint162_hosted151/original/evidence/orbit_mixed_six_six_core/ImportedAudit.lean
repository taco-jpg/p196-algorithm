import P196.Actual196FifteenZeroSevenSixSixAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSevenSixSixAncestorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_sixteen_twelve_nine_twelve_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,9,12,0]) : False := by
  exact @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_sixteen_twelve_nine_twelve_zero_impossible t L d hL hd hp
#print axioms Actual196FifteenZeroSevenSixSixAncestorHistory.actual_sixteen_twelve_nine_twelve_zero_impossible

#check @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_mixed_six_six_ancestor_history
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hB4 : 4≤B) (hB17 : B≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,6,B]) :
    MixedSixSixActualHistory t L B d := by
  exact @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_mixed_six_six_ancestor_history t L B d hL hB4 hB17 hd hp
#print axioms Actual196FifteenZeroSevenSixSixAncestorHistory.actual_mixed_six_six_ancestor_history


#check @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_sixteen_twelve_nine_twelve_zero_impossible
#check @Actual196FifteenZeroSevenSixSixAncestorHistory.actual_mixed_six_six_ancestor_history
