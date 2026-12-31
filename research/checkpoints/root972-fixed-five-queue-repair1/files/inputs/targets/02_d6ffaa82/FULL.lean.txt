import P196.Direct196Overflow.BNineSixteenTwelveFourCap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumn SevenColumnProjection
set_option autoImplicit false
example :
    fastPrefixPredecessors [9,16,12,4,12,4,16] = [[4,18,5,12,5,12,7]] :=
  Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor
example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[9,16,12,4,12,4,16]) : False :=
  Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible t n d can head
#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.cached_single_predecessor
#print axioms Direct196Overflow.BNineSixteenTwelveFourCap.actual_nine_sixteen_twelve_four_impossible
