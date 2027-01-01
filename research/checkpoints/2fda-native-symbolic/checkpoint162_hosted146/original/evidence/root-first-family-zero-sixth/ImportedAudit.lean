import P196.Actual196SixThirteenFirstFamilyZeroSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh

open Actual196SixThirteenFirstFamilyZeroSixth
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_six_six_zero_sixth_growing_history
example
    (t L T : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hT12 : 12≤T) (hT17 : T≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,6,3,8,6,0,T]) :
    ZeroSixthGrowingHistory t L T d := by
  exact @Actual196SixThirteenFirstFamilyZeroSixth.actual_six_six_zero_sixth_growing_history t L T d hL hT12 hT17 hd hp
#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_six_six_zero_sixth_growing_history

#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_twelve_twelve_one_high_seventh_history
example
    (t L R : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hR5 : 5≤R) (hR15 : R≤15) (hR9 : R≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,1,R]) :
    OneHighSeventhTwoStepHistory t L R d := by
  exact @Actual196SixThirteenFirstFamilyZeroSixth.actual_twelve_twelve_one_high_seventh_history t L R d hL hR5 hR15 hR9 hd hp
#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_twelve_twelve_one_high_seventh_history

#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_first_family_zero_sixth_history
example
    (t L n c : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hn : n<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[12,12,6,16,12,1,5+n+9*c]) :
    OneHighSeventhTwoStepHistory t L (5+n+9*c) d := by
  exact @Actual196SixThirteenFirstFamilyZeroSixth.actual_first_family_zero_sixth_history t L n c d hL hn hc hd hp
#print axioms Actual196SixThirteenFirstFamilyZeroSixth.actual_first_family_zero_sixth_history

#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_six_six_zero_sixth_growing_history
#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_twelve_twelve_one_high_seventh_history
#check @Actual196SixThirteenFirstFamilyZeroSixth.actual_first_family_zero_sixth_history
