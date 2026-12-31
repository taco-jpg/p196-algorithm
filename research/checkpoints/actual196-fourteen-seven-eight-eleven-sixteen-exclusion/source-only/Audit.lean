import P196.Actual196NongrowthAdjacency.FourteenSevenEightElevenSixteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FourteenSevenEightElevenSixteenExclusion
set_option autoImplicit false

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[3,11,16,12,3]) : False :=
  actual_three_eleven_sixteen_twelve_three_impossible t L d hL can word

#print axioms actual_three_eleven_sixteen_twelve_three_impossible

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,7,8,11,16]) : False :=
  actual_fourteen_seven_eight_eleven_sixteen_impossible t L d hL can word

#print axioms actual_fourteen_seven_eight_eleven_sixteen_impossible
