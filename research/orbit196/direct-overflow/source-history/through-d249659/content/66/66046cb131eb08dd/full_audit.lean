import P196.Direct196Overflow.BFiveTwelveTenTwelveNineExcluded
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false

example (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : False :=
  Direct196Overflow.BFiveTwelveTenTwelveNineExcluded.actual_five_twelve_ten_twelve_nine_impossible
    t L d room late can head

#print axioms Direct196Overflow.BFiveTwelveTenTwelveNineExcluded.actual_five_twelve_ten_twelve_nine_impossible
