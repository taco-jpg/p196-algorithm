import P196.Actual196TenThreeFourZeroHighSixthHighBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthNonzero
open Actual196NineThirteenNineIncoming
open Actual196TenThreeFourZeroHighSixthIncoming
open Actual196NineThirteenNineHighBit
open Actual196TenThreeFourZeroHighSixthHighBit

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthIncomingHistory t L v d) :
    FirstPHighSixthHighBitHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthHighBit.refine_first_p_high_sixth_high_bit t L v d hv old

#check @Actual196TenThreeFourZeroHighSixthHighBit.refine_first_p_high_sixth_high_bit
#print axioms Actual196TenThreeFourZeroHighSixthHighBit.refine_first_p_high_sixth_high_bit

example (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthHighBitHistory t L v d) :
    FirstPHighSixthIncomingHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthHighBit.first_p_high_sixth_high_bit_preserves t L v d h

#check @Actual196TenThreeFourZeroHighSixthHighBit.first_p_high_sixth_high_bit_preserves
#print axioms Actual196TenThreeFourZeroHighSixthHighBit.first_p_high_sixth_high_bit_preserves

example (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthHighBitHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthHighBit.actual_ten_three_four_zero_high_sixth_high_bit t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroHighSixthHighBit.actual_ten_three_four_zero_high_sixth_high_bit
#print axioms Actual196TenThreeFourZeroHighSixthHighBit.actual_ten_three_four_zero_high_sixth_high_bit

#check @Actual196TenThreeFourZeroHighSixthHighBit.refine_first_p_high_sixth_high_bit
#check @Actual196TenThreeFourZeroHighSixthHighBit.first_p_high_sixth_high_bit_preserves
#check @Actual196TenThreeFourZeroHighSixthHighBit.actual_ten_three_four_zero_high_sixth_high_bit
