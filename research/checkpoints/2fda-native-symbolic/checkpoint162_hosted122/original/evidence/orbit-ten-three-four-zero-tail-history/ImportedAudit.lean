import P196.Actual196TenThreeFourZeroTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthEarlier
open Actual196NineThirteenNineTailHistory
open Actual196TenThreeFourZeroTailHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthHighBitEarlierHistory t L v d) :
    FirstPHighSixthTailHistory t L v d :=
  @Actual196TenThreeFourZeroTailHistory.refine_first_p_high_sixth_tail t L v d old

#check @Actual196TenThreeFourZeroTailHistory.refine_first_p_high_sixth_tail
#print axioms Actual196TenThreeFourZeroTailHistory.refine_first_p_high_sixth_tail

example
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthTailHistory t L v d) :
    FirstPHighSixthHighBitEarlierHistory t L v d :=
  @Actual196TenThreeFourZeroTailHistory.first_p_high_sixth_tail_preserves t L v d h

#check @Actual196TenThreeFourZeroTailHistory.first_p_high_sixth_tail_preserves
#print axioms Actual196TenThreeFourZeroTailHistory.first_p_high_sixth_tail_preserves

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthTailHistory t L v d :=
  @Actual196TenThreeFourZeroTailHistory.actual_ten_three_four_zero_tail t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroTailHistory.actual_ten_three_four_zero_tail
#print axioms Actual196TenThreeFourZeroTailHistory.actual_ten_three_four_zero_tail

#check @Actual196TenThreeFourZeroTailHistory.refine_first_p_high_sixth_tail
#check @Actual196TenThreeFourZeroTailHistory.first_p_high_sixth_tail_preserves
#check @Actual196TenThreeFourZeroTailHistory.actual_ten_three_four_zero_tail
