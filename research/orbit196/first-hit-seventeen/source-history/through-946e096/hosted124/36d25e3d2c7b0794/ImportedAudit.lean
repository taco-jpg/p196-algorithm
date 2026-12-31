import P196.Actual196NineThirteenNineSixthZero

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196TenThreeFourZeroHighSixthEarlier
open Actual196NineThirteenNineSixthZero

example
    (t L v : Nat) (d : Nat → Nat)
    (old : FourSixteenNineHighSixthEarlierHistory t L v d) : False :=
  Actual196NineThirteenNineSixthZero.four_sixteen_nine_high_history_impossible t L v d old

example
    (t L v s : Nat) (d : Nat → Nat) (hs : s<2)
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) : s=0 :=
  Actual196NineThirteenNineSixthZero.nine_thirteen_nine_history_sixth_zero t L v s d hs old

example
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) : s=0 :=
  Actual196NineThirteenNineSixthZero.actual_nine_thirteen_nine_sixth_zero t L v s d hL hv hs hd hp

example
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthHighBitEarlierHistory t L v d) :
    FirstPHighSixthZeroHistory t L v d :=
  Actual196NineThirteenNineSixthZero.refine_first_p_high_sixth_zero t L v d old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthZeroHistory t L v d) :
    FirstPHighSixthHighBitEarlierHistory t L v d :=
  Actual196NineThirteenNineSixthZero.first_p_high_sixth_zero_preserves t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthZeroHistory t L v d :=
  Actual196NineThirteenNineSixthZero.actual_ten_three_four_zero_sixth_zero t L v d hL hv hd hp

#check Actual196NineThirteenNineSixthZero.four_sixteen_nine_high_history_impossible
#print axioms Actual196NineThirteenNineSixthZero.four_sixteen_nine_high_history_impossible
#check Actual196NineThirteenNineSixthZero.nine_thirteen_nine_history_sixth_zero
#print axioms Actual196NineThirteenNineSixthZero.nine_thirteen_nine_history_sixth_zero
#check Actual196NineThirteenNineSixthZero.actual_nine_thirteen_nine_sixth_zero
#print axioms Actual196NineThirteenNineSixthZero.actual_nine_thirteen_nine_sixth_zero
#check Actual196NineThirteenNineSixthZero.refine_first_p_high_sixth_zero
#print axioms Actual196NineThirteenNineSixthZero.refine_first_p_high_sixth_zero
#check Actual196NineThirteenNineSixthZero.first_p_high_sixth_zero_preserves
#print axioms Actual196NineThirteenNineSixthZero.first_p_high_sixth_zero_preserves
#check Actual196NineThirteenNineSixthZero.actual_ten_three_four_zero_sixth_zero
#print axioms Actual196NineThirteenNineSixthZero.actual_ten_three_four_zero_sixth_zero

#check @Actual196NineThirteenNineSixthZero.four_sixteen_nine_high_history_impossible
#check @Actual196NineThirteenNineSixthZero.nine_thirteen_nine_history_sixth_zero
#check @Actual196NineThirteenNineSixthZero.actual_nine_thirteen_nine_sixth_zero
#check @Actual196NineThirteenNineSixthZero.refine_first_p_high_sixth_zero
#check @Actual196NineThirteenNineSixthZero.first_p_high_sixth_zero_preserves
#check @Actual196NineThirteenNineSixthZero.actual_ten_three_four_zero_sixth_zero
