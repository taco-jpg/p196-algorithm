import P196.CapActualFourTenSixteenSevenGrowingRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open CapActualFourTenSixteenSevenGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFourTenSixteenSevenGrowingRestriction.actual_four_ten_sixteen_seven_growing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,10,16,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] :=
  CapActualFourTenSixteenSevenGrowingRestriction.actual_four_ten_sixteen_seven_growing_predecessor t L d hL hd hp
#print axioms CapActualFourTenSixteenSevenGrowingRestriction.actual_four_ten_sixteen_seven_growing_predecessor

#check @CapActualFourTenSixteenSevenGrowingRestriction.actual_four_ten_sixteen_seven_growing_predecessor
