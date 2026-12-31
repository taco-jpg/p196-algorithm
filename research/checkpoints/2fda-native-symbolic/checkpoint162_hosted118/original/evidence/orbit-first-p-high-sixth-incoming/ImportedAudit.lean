import P196.Actual196TenThreeFourZeroHighSixthIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthNonzero
open Actual196NineThirteenNineIncoming
open Actual196TenThreeFourZeroHighSixthIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthNonzeroHistory t L v d) :
    FirstPHighSixthIncomingHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthIncoming.refine_first_p_high_sixth_incoming t L v d hv old

#check @Actual196TenThreeFourZeroHighSixthIncoming.refine_first_p_high_sixth_incoming
#print axioms Actual196TenThreeFourZeroHighSixthIncoming.refine_first_p_high_sixth_incoming

example (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthIncomingHistory t L v d) :
    FirstPHighSixthNonzeroHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthIncoming.first_p_high_sixth_incoming_preserves t L v d h

#check @Actual196TenThreeFourZeroHighSixthIncoming.first_p_high_sixth_incoming_preserves
#print axioms Actual196TenThreeFourZeroHighSixthIncoming.first_p_high_sixth_incoming_preserves

example (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthIncomingHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthIncoming.actual_ten_three_four_zero_high_sixth_incoming t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroHighSixthIncoming.actual_ten_three_four_zero_high_sixth_incoming
#print axioms Actual196TenThreeFourZeroHighSixthIncoming.actual_ten_three_four_zero_high_sixth_incoming

#check @Actual196TenThreeFourZeroHighSixthIncoming.refine_first_p_high_sixth_incoming
#check @Actual196TenThreeFourZeroHighSixthIncoming.first_p_high_sixth_incoming_preserves
#check @Actual196TenThreeFourZeroHighSixthIncoming.actual_ten_three_four_zero_high_sixth_incoming
