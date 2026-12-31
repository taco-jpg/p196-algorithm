import P196.CapActualSixThirteenNineEightFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
open Actual196SixThirteenFourSevenObstruction
open CapActualThirteenSixNineSeventeenRestriction
open CapActualSixThirteenNineEightFifth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSixThirteenNineEightFifth.actual_three_six_nine_fourteen_low_impossible
example
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,6,9,14,u]) : False :=
  CapActualSixThirteenNineEightFifth.actual_three_six_nine_fourteen_low_impossible t L u d hL hu hd hp
#print axioms CapActualSixThirteenNineEightFifth.actual_three_six_nine_fourteen_low_impossible

#check @CapActualSixThirteenNineEightFifth.actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
example
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,9,8,u]) :
    ∃ e K p q r D,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ D<19 ∧
      wordPrefix (columnSum e K) 5=[15,7+9*p,2+9*q,6+9*r,D] ∧
      5≤u ∧ (u=8 → ∃ z, z<2 ∧ D=2+9*z) :=
  CapActualSixThirteenNineEightFifth.actual_six_thirteen_nine_eight_low_fifth_growing_predecessor t L u d hL hu hd hp
#print axioms CapActualSixThirteenNineEightFifth.actual_six_thirteen_nine_eight_low_fifth_growing_predecessor

#check @CapActualSixThirteenNineEightFifth.actual_four_ten_sixteen_seven_fifteen_three_predecessors
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,10,16,7,15]) :
    ∃ e K f H g J p q r z,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] ∧
      wordPrefix (columnSum e K) 5=[13,6,9,17,16] ∧
      wordPrefix (columnSum f H) 5=[6,13,9,8,8] ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ 5≤J ∧ J+1=H ∧
      nextWidth (columnSum g J) J=H ∧
      (∀ i, i<H → nextColumns (columnSum g J) J i=columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum g J) 5=
        [15,7+9*p,2+9*q,6+9*r,2+9*z] :=
  CapActualSixThirteenNineEightFifth.actual_four_ten_sixteen_seven_fifteen_three_predecessors t L d hL hd hp
#print axioms CapActualSixThirteenNineEightFifth.actual_four_ten_sixteen_seven_fifteen_three_predecessors

#check @CapActualSixThirteenNineEightFifth.actual_three_six_nine_fourteen_low_impossible
#check @CapActualSixThirteenNineEightFifth.actual_six_thirteen_nine_eight_low_fifth_growing_predecessor
#check @CapActualSixThirteenNineEightFifth.actual_four_ten_sixteen_seven_fifteen_three_predecessors
