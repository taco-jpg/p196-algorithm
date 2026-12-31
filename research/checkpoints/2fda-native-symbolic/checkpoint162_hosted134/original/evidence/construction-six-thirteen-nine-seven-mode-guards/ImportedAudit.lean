import P196.Actual196SixThirteenNineSevenModeGuards

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[3,16]) : False := by
  exact Actual196SixThirteenNineSevenModeGuards.actual_three_sixteen_impossible t L d hL hd hp

#check @Actual196SixThirteenNineSevenModeGuards.actual_three_sixteen_impossible
#print axioms Actual196SixThirteenNineSevenModeGuards.actual_three_sixteen_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,18]) : False := by
  exact Actual196SixThirteenNineSevenModeGuards.actual_seven_eighteen_impossible t L d hL hd hp

#check @Actual196SixThirteenNineSevenModeGuards.actual_seven_eighteen_impossible
#print axioms Actual196SixThirteenNineSevenModeGuards.actual_seven_eighteen_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[15,16]) : False := by
  exact Actual196SixThirteenNineSevenModeGuards.actual_fifteen_sixteen_impossible t L d hL hd hp

#check @Actual196SixThirteenNineSevenModeGuards.actual_fifteen_sixteen_impossible
#print axioms Actual196SixThirteenNineSevenModeGuards.actual_fifteen_sixteen_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,13]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) := by
  exact Actual196SixThirteenNineSevenModeGuards.actual_seven_thirteen_growing_predecessor t L d hL hd hp

#check @Actual196SixThirteenNineSevenModeGuards.actual_seven_thirteen_growing_predecessor
#print axioms Actual196SixThirteenNineSevenModeGuards.actual_seven_thirteen_growing_predecessor

#check @Actual196SixThirteenNineSevenModeGuards.actual_three_sixteen_impossible
#check @Actual196SixThirteenNineSevenModeGuards.actual_seven_eighteen_impossible
#check @Actual196SixThirteenNineSevenModeGuards.actual_fifteen_sixteen_impossible
#check @Actual196SixThirteenNineSevenModeGuards.actual_seven_thirteen_growing_predecessor
