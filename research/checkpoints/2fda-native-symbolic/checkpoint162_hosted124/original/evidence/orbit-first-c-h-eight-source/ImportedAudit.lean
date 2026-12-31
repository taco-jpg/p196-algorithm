import P196.Actual196OneNineEightEightGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,8,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,17,0,17] := by
  exact Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source t L d hL hd hp

#print Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source
#print axioms Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source
#check @Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source

#check @Actual196OneNineEightEightGrowingRestriction.actual_one_nine_eight_eight_growing_source
