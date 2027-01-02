import P196.Actual196HighFourthEighteenGenuineConstantGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
open Actual196HighFourthEighteenGenuineConstantArm


set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGenuineConstantGrowing.actual_five_seven_nine_eleven_growing_history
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
        (K=7 → r=0 ∧ n=z) := by
  exact @Actual196HighFourthEighteenGenuineConstantGrowing.actual_five_seven_nine_eleven_growing_history t L d hL hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantGrowing.actual_five_seven_nine_eleven_growing_history

#check @Actual196HighFourthEighteenGenuineConstantGrowing.actual_two_fourteen_eleven_bit_four_predecessors
example
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,11,5+2*b]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      K+1=L ∧ 5≤K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      nextWidth (columnSum q K) K=K ∧
      (∀ j, j<K → nextColumns (columnSum q K) K j=columnSum f K j) ∧
      DecimalDigits.carry (columnSum q K) K=0 ∧
      wordPrefix (columnSum e L) 4=[1,7,5,12+b] ∧
      wordPrefix (columnSum f K) 4=[10,15,9,2+b] ∧
      wordPrefix (columnSum q K) 4=[5,7,9,11] ∧
      4≤t ∧ 8≤K ∧ ∃ (u : Nat → Nat) (U : Nat),
        Canonical (orbit 196 ((((t-1)-1)-1)-1)) u U ∧ U+1=K ∧ 7≤U ∧
        nextWidth (columnSum u U) U=K ∧
        (∀ j, j<K → nextColumns (columnSum u U) U j=columnSum q K j) ∧
        DecimalDigits.carry (columnSum u U) U=1 ∧
        ∃ p z r n, FiveTwelveGrowingPorts (columnSum u U) U p z r n ∧
          DecimalDigits.carry (columnSum u U) 4=r ∧
          wordPrefix (columnSum u U) 4=[14,2+9*p,7+9*z,4+9*r] ∧
          (U=7 → r=0 ∧ n=z) := by
  exact @Actual196HighFourthEighteenGenuineConstantGrowing.actual_two_fourteen_eleven_bit_four_predecessors t L b d hL hb hd hp

#print axioms Actual196HighFourthEighteenGenuineConstantGrowing.actual_two_fourteen_eleven_bit_four_predecessors

#check @Actual196HighFourthEighteenGenuineConstantGrowing.actual_five_seven_nine_eleven_growing_history
#check @Actual196HighFourthEighteenGenuineConstantGrowing.actual_two_fourteen_eleven_bit_four_predecessors
