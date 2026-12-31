import P196.Actual196TenThreeFourZeroHighSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthHighBitHistory t L v d) :
    FirstPHighSixthHighBitEarlierHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthEarlier.refine_first_p_high_sixth_high_bit_earlier t L v d hv old

#check @Actual196TenThreeFourZeroHighSixthEarlier.refine_first_p_high_sixth_high_bit_earlier
#print axioms Actual196TenThreeFourZeroHighSixthEarlier.refine_first_p_high_sixth_high_bit_earlier

example (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthHighBitEarlierHistory t L v d) :
    FirstPHighSixthHighBitHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthEarlier.first_p_high_sixth_high_bit_earlier_preserves t L v d h

#check @Actual196TenThreeFourZeroHighSixthEarlier.first_p_high_sixth_high_bit_earlier_preserves
#print axioms Actual196TenThreeFourZeroHighSixthEarlier.first_p_high_sixth_high_bit_earlier_preserves

example (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthHighBitEarlierHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthEarlier.actual_ten_three_four_zero_high_sixth_earlier t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroHighSixthEarlier.actual_ten_three_four_zero_high_sixth_earlier
#print axioms Actual196TenThreeFourZeroHighSixthEarlier.actual_ten_three_four_zero_high_sixth_earlier

#check @Actual196TenThreeFourZeroHighSixthEarlier.refine_first_p_high_sixth_high_bit_earlier
#check @Actual196TenThreeFourZeroHighSixthEarlier.first_p_high_sixth_high_bit_earlier_preserves
#check @Actual196TenThreeFourZeroHighSixthEarlier.actual_ten_three_four_zero_high_sixth_earlier
