import P196.CapActualOneOneZeroTenFourTenSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement
open CapActualOneOneZeroTenFourTenSixthHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualOneOneZeroTenFourTenSixthHistory.refine_ten_zero_zero_nine_sixth
example
    (t L p : Nat) (d : Nat → Nat)
    (old : TenZeroZeroNineActualHistory t L 14 d)
    (hpbit : p<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[10,0,0,9,14,5+9*p]) :
    TenZeroZeroNineSixthHistory t L p d := by
  exact @CapActualOneOneZeroTenFourTenSixthHistory.refine_ten_zero_zero_nine_sixth t L p d old hpbit hL hp
#print axioms CapActualOneOneZeroTenFourTenSixthHistory.refine_ten_zero_zero_nine_sixth

#check @CapActualOneOneZeroTenFourTenSixthHistory.refine_one_one_zero_ten_four_ten_sixth
example
    (t L : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourRefinedHistory t L d) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[1,1,0,10,4,10]) :
    OneOneZeroTenFourTenSixthHistory t L d := by
  exact @CapActualOneOneZeroTenFourTenSixthHistory.refine_one_one_zero_ten_four_ten_sixth t L d old hL hp
#print axioms CapActualOneOneZeroTenFourTenSixthHistory.refine_one_one_zero_ten_four_ten_sixth

#check @CapActualOneOneZeroTenFourTenSixthHistory.refine_ten_zero_zero_nine_sixth
#check @CapActualOneOneZeroTenFourTenSixthHistory.refine_one_one_zero_ten_four_ten_sixth
