import P196.Actual196HighFourthEighteenGenuineConstantBitRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterOneZero
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open Actual196HighFourthEighteenGenuineConstantGrowing


set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_fourteen_eleven_seven_four_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,11,7,4]) : False := by
  exact @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_fourteen_eleven_seven_four_impossible t L d hL hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_fourteen_eleven_seven_four_impossible

#check @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_five_seven_nine_eleven_growing_history_restricted
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,9,11]) :
    8≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4=r ∧
        wordPrefix (columnSum e K) 4=[14,2+9*p,7+9*z,4+9*r] ∧
        (K=7 → r=0 ∧ n=z) ∧
        (p=0 ∨ z=1 ∨ r=1) := by
  exact @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_five_seven_nine_eleven_growing_history_restricted t L d hL hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_five_seven_nine_eleven_growing_history_restricted

#check @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_fourteen_eleven_seven_four_impossible
#check @Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_five_seven_nine_eleven_growing_history_restricted
