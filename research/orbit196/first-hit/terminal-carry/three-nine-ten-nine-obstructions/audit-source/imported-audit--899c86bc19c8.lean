import P196.Actual196ThreeNineTenNineSmallFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196ThreeNineTenNineSmallFifthObstruction

set_option autoImplicit false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196ThreeNineTenNineSmallFifthObstruction.actual_three_nine_ten_nine_small_fifth_impossible

example
    (t L A : Nat) (d : Nat → Nat) (hL : 6≤L) (hA : A≤2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,9,10,9,A]) : False :=
  actual_three_nine_ten_nine_small_fifth_impossible t L A d hL hA hd hp

#print axioms Actual196ThreeNineTenNineSmallFifthObstruction.actual_three_nine_ten_nine_small_fifth_impossible

#check @Actual196ThreeNineTenNineSmallFifthObstruction.actual_three_nine_ten_nine_small_fifth_impossible
