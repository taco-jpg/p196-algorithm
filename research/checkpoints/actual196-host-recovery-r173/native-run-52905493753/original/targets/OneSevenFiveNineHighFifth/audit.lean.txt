import P196.Actual196NongrowthAdjacency.OneSevenFiveNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.OneSevenFiveNineHighFifth
set_option autoImplicit false
example
    (s : List Nat) (tail : OverflowTail [7,5,9] s 10 1 1) : s=[15,9,9] := one_seven_five_nine_growing_tail s tail
example
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,7,5,9,X])
    (choice : X=17 ∨ X=18) : GrowingHistory t L X d :=
  actual_one_seven_five_nine_high_fifth_growing_predecessor t L X d hL can word choice
#print GrowingHistory
#print axioms one_seven_five_nine_growing_tail
#print axioms actual_one_seven_five_nine_high_fifth_growing_predecessor
