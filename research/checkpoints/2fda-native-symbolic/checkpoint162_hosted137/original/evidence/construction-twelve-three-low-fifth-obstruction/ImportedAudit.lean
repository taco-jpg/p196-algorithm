import P196.Actual196TwelveThreeLowFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwelveThreeLowFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L q r D : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hq : q<2) (hr : r<2) (hD : D≤15) (hDne : D≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[12,3,6+9*q,7+9*r,D]) : False := by
  exact Actual196TwelveThreeLowFifthObstruction.actual_twelve_three_low_fifth_impossible
    t L q r D d hL hq hr hD hDne hd hp

#check @Actual196TwelveThreeLowFifthObstruction.actual_twelve_three_low_fifth_impossible
#print axioms Actual196TwelveThreeLowFifthObstruction.actual_twelve_three_low_fifth_impossible

#check @Actual196TwelveThreeLowFifthObstruction.actual_twelve_three_low_fifth_impossible
