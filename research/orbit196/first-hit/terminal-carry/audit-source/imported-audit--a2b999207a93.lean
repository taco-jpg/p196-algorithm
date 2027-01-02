import P196.Actual196HighFourthEighteenGenuineNineBranch

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196HighFourthEighteenGenuineTwelveSixThirteen


set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGenuineNineBranch.actual_one_ten_sixteen_small_fourth_impossible
example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,10,16,U]) : False :=
  @Actual196HighFourthEighteenGenuineNineBranch.actual_one_ten_sixteen_small_fourth_impossible t L U d hL hU hd hp

#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_one_ten_sixteen_small_fourth_impossible

#check @Actual196HighFourthEighteenGenuineNineBranch.actual_twelve_six_thirteen_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,6,13,0]) : False :=
  @Actual196HighFourthEighteenGenuineNineBranch.actual_twelve_six_thirteen_zero_impossible t L d hL hd hp

#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_twelve_six_thirteen_zero_impossible

#check @Actual196HighFourthEighteenGenuineNineBranch.actual_fourteen_eighteen_genuine_nine_predecessor
example
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ v<2 ∧ wordPrefix (columnSum q K) 6=
        [12,6,13,9,10+2*p,1+3*p+2*r+9*v] :=
  @Actual196HighFourthEighteenGenuineNineBranch.actual_fourteen_eighteen_genuine_nine_predecessor t L p r d hL hpbit hrbit hd hp

#print axioms Actual196HighFourthEighteenGenuineNineBranch.actual_fourteen_eighteen_genuine_nine_predecessor


#check @Actual196HighFourthEighteenGenuineNineBranch.actual_one_ten_sixteen_small_fourth_impossible
#check @Actual196HighFourthEighteenGenuineNineBranch.actual_twelve_six_thirteen_zero_impossible
#check @Actual196HighFourthEighteenGenuineNineBranch.actual_fourteen_eighteen_genuine_nine_predecessor
