import P196.Actual196TenThreeFourZeroHighSixthGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TenThreeFourZeroHighSixthGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (K v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthFrame K v q :=
  Actual196TenThreeFourZeroHighSixthGrowingHistory.ten_three_four_zero_high_sixth_growing_frame K v q hK hv ha hg hp

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthGrowingHistory t L v d :=
  Actual196TenThreeFourZeroHighSixthGrowingHistory.actual_ten_three_four_zero_high_sixth_growing_history t L v d hL hv hd hp

#check @Actual196TenThreeFourZeroHighSixthGrowingHistory.ten_three_four_zero_high_sixth_growing_frame
#print axioms Actual196TenThreeFourZeroHighSixthGrowingHistory.ten_three_four_zero_high_sixth_growing_frame
#check @Actual196TenThreeFourZeroHighSixthGrowingHistory.actual_ten_three_four_zero_high_sixth_growing_history
#print axioms Actual196TenThreeFourZeroHighSixthGrowingHistory.actual_ten_three_four_zero_high_sixth_growing_history

#check @Actual196TenThreeFourZeroHighSixthGrowingHistory.ten_three_four_zero_high_sixth_growing_frame
#check @Actual196TenThreeFourZeroHighSixthGrowingHistory.actual_ten_three_four_zero_high_sixth_growing_history
