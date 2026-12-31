import P196.Actual196SixThirteenNineSevenRefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Agent124.FastPred
open Actual196SixThirteenNineSevenRefinement

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,13,9,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K=0 →
        K=L ∧ wordPrefix (columnSum e K) 4=[3,6,9,13]) :=
  @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_predecessor t L d hL hd hp

#check @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_predecessor
#print axioms Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_predecessor

example
    (t L v : Nat) (d : Nat → Nat) (hL : 7≤L) (hv : 17≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[3,6,9,13,13,v]) : False :=
  @Actual196SixThirteenNineSevenRefinement.actual_three_six_nine_thirteen_thirteen_large_impossible t L v d hL hv hd hp

#check @Actual196SixThirteenNineSevenRefinement.actual_three_six_nine_thirteen_thirteen_large_impossible
#print axioms Actual196SixThirteenNineSevenRefinement.actual_three_six_nine_thirteen_thirteen_large_impossible

example
    (t L v : Nat) (d : Nat → Nat) (hL : 7≤L) (hv : 15≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,8,v]) : False :=
  @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_eight_large_impossible t L v d hL hv hd hp

#check @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_eight_large_impossible
#print axioms Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_eight_large_impossible

#check @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_predecessor
#check @Actual196SixThirteenNineSevenRefinement.actual_three_six_nine_thirteen_thirteen_large_impossible
#check @Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_eight_large_impossible
