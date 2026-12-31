import P196.Actual196OneNineEightSevenGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L C : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hC : C≤9) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,14,C]) : False :=
  Actual196OneNineEightSevenGrowingRestriction.actual_two_fourteen_small_third_impossible
    t L C d hL hC hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[5,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 3≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 :=
  Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
    t L d hL hd hp

example (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,8,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,17,0,16] :=
  Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
    t L d hL hd hp

#check Actual196OneNineEightSevenGrowingRestriction.actual_two_fourteen_small_third_impossible
#print axioms Actual196OneNineEightSevenGrowingRestriction.actual_two_fourteen_small_third_impossible
#check Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
#print axioms Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
#check Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
#print axioms Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source

#check @Actual196OneNineEightSevenGrowingRestriction.actual_two_fourteen_small_third_impossible
#check @Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
#check @Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
