import P196.Actual196NongrowthAdjacency.TwoFourteenElevenNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open P196.Actual196NongrowthAdjacency.TwoFourteenElevenNineHighFifth
set_option autoImplicit false
example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,7,5,14]) :
    columnSum d L 4≤14 :=
  actual_one_seven_five_fourteen_fifth_le_fourteen t L d hL can word
example (s : List Nat) (h : NoOverflow [2,14,11,9] s 0 0) :
    s=[1,7,5,9] ∨ s=[1,7,5,14] :=
  nongrowing_two_fourteen_eleven_nine_source s h
example (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,14,11,9,X])
    (choice : X=14 ∨ X=16) : IncomingHistory t L X d :=
  actual_two_fourteen_eleven_nine_high_fifth_predecessor t L X d hL can word choice
#print axioms actual_one_seven_five_fourteen_fifth_le_fourteen
#print axioms nongrowing_two_fourteen_eleven_nine_source
#print axioms actual_two_fourteen_eleven_nine_high_fifth_predecessor
