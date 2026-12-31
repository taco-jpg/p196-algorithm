import P196.Actual196TenThreeFourZeroHighSixthNonzero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196NineThirteenZeroObstruction
open Actual196TenThreeFourZeroHighSixthNonzero

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthGrowingHistory t L v d) :
    FirstPHighSixthNonzeroHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthNonzero.refine_first_p_high_sixth_nonzero t L v d old

#check @Actual196TenThreeFourZeroHighSixthNonzero.refine_first_p_high_sixth_nonzero
#print axioms Actual196TenThreeFourZeroHighSixthNonzero.refine_first_p_high_sixth_nonzero

example (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthNonzeroHistory t L v d) :
    FirstPHighSixthGrowingHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthNonzero.first_p_high_sixth_nonzero_preserves t L v d h

#check @Actual196TenThreeFourZeroHighSixthNonzero.first_p_high_sixth_nonzero_preserves
#print axioms Actual196TenThreeFourZeroHighSixthNonzero.first_p_high_sixth_nonzero_preserves

example (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthNonzeroHistory t L v d :=
  @Actual196TenThreeFourZeroHighSixthNonzero.actual_ten_three_four_zero_high_sixth_nonzero t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroHighSixthNonzero.actual_ten_three_four_zero_high_sixth_nonzero
#print axioms Actual196TenThreeFourZeroHighSixthNonzero.actual_ten_three_four_zero_high_sixth_nonzero

#check @Actual196TenThreeFourZeroHighSixthNonzero.refine_first_p_high_sixth_nonzero
#check @Actual196TenThreeFourZeroHighSixthNonzero.first_p_high_sixth_nonzero_preserves
#check @Actual196TenThreeFourZeroHighSixthNonzero.actual_ten_three_four_zero_high_sixth_nonzero
