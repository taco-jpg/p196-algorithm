import P196.Actual196FifteenZeroSevenSixFifteenAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenZeroSevenSixFifteenAncestorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenZeroSevenSixFifteenAncestorHistory.actual_mixed_six_fifteen_ancestor_history
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,15,B]) :
    MixedSixFifteenActualHistory t L B d := by
  exact @Actual196FifteenZeroSevenSixFifteenAncestorHistory.actual_mixed_six_fifteen_ancestor_history t L B d hL hd hp
#print axioms Actual196FifteenZeroSevenSixFifteenAncestorHistory.actual_mixed_six_fifteen_ancestor_history

#check @Actual196FifteenZeroSevenSixFifteenAncestorHistory.actual_mixed_six_fifteen_ancestor_history
