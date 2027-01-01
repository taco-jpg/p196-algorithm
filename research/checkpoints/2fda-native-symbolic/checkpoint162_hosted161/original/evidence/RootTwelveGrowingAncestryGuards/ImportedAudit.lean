import P196.Actual196TwelveGrowingAncestryObstructions

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness


set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_thirteen_impossible
example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,15,13,U]) : False :=
  @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_thirteen_impossible t L U d hL hd hp

#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_thirteen_impossible

#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_six_four_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,6,4,0]) : False :=
  @Actual196TwelveGrowingAncestryObstructions.actual_twelve_six_four_zero_impossible t L d hL hd hp

#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_six_four_zero_impossible

#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_four_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,15,4,0]) : False :=
  @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_four_zero_impossible t L d hL hd hp

#print axioms Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_four_zero_impossible


#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_thirteen_impossible
#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_six_four_zero_impossible
#check @Actual196TwelveGrowingAncestryObstructions.actual_twelve_fifteen_four_zero_impossible
