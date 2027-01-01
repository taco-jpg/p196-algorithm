import P196.Actual196SixThirteenNineSevenSelectedSeventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L C : Nat) (d : Nat → Nat) (hL : 8≤L) (hC : 14≤C)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,10,6,C]) : False := by
  exact Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_ten_six_large_seventh_impossible
    t L C d hL hC hd hp
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_ten_six_large_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_ten_six_large_seventh_impossible

example
    (t L C : Nat) (d : Nat → Nat) (hL : 8≤L) (hC : C≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,12,14,C]) : False := by
  exact Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_twelve_fourteen_small_seventh_impossible
    t L C d hL hC hd hp
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_twelve_fourteen_small_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_twelve_fourteen_small_seventh_impossible

example
    (t L v : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hv12 : 12≤v) (hv13 : v≤13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,1,14,v]) : False := by
  exact Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_one_fourteen_selected_seventh_impossible
    t L v d hL hv12 hv13 hd hp
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_one_fourteen_selected_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_one_fourteen_selected_seventh_impossible

example
    (t L v : Nat) (d : Nat → Nat) (hL : 8≤L) (hv : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,6,9,v]) : False := by
  exact Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_six_nine_small_seventh_impossible
    t L v d hL hv hd hp
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_six_nine_small_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_six_nine_small_seventh_impossible

#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_ten_six_large_seventh_impossible
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_twelve_fourteen_small_seventh_impossible
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_one_fourteen_selected_seventh_impossible
#check @Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_six_nine_small_seventh_impossible
