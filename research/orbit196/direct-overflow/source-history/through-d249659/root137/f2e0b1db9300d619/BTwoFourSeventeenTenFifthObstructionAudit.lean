import P196.Direct196Overflow.BTwoFourSeventeenTenFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

#check (@Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_one_two_eight_fifteen_zero_impossible :
  ∀ (t L : Nat) (d : Nat → Nat), 6≤L →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 5=[1,2,8,15,0] → False)

#check (@Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_two_four_seventeen_ten_low_fifth_impossible :
  ∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 →
    Canonical (orbit 196 t) d L →
    wordPrefix (columnSum d L) 5=[2,4,17,10,2*h] → False)

#check (@Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible :
  ∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 →
    Canonical (orbit 196 t) d L → carry (columnSum d L) L=0 →
    wordPrefix (nextColumns (columnSum d L) L) 5=[4,9,15,1,1+5*h] → False)

#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_one_two_eight_fifteen_zero_impossible
#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_two_four_seventeen_ten_low_fifth_impossible
#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible
