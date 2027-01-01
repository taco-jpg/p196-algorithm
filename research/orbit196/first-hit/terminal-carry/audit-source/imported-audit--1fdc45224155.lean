import P196.Actual196FiveFourteenNineNineGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FiveFourteenNineNineGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FiveFourteenNineNineGrowingRestriction.same_actual_five_fourteen_growing_prefix
example
    (t L K : Nat) (d e : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i)
    (hg : DecimalDigits.carry (columnSum e K) K=1)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    5≤K ∧ K+1=L ∧ wordPrefix (columnSum e K) 4=[14,18,0,18] := by
  exact @Actual196FiveFourteenNineNineGrowingRestriction.same_actual_five_fourteen_growing_prefix
    t L K d e hL he hw hmap hg hp
#print axioms Actual196FiveFourteenNineNineGrowingRestriction.same_actual_five_fourteen_growing_prefix

#check @Actual196FiveFourteenNineNineGrowingRestriction.same_actual_five_fourteen_growing_prefix
