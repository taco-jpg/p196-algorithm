import P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
set_option autoImplicit false
example
    (s : List Nat) (tail : OverflowTail [7,9,9] s 14 1 1) :
    ∃ p z r, p<2 ∧ z<2 ∧ r<2 ∧ s=[2+9*p,7+9*z,2+9*r] := five_seven_nine_nine_growing_tail s tail
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[5,7,9,9]) :
    columnSum d L 4≤12 := actual_five_seven_nine_nine_fifth_le_twelve t L d hL can word
#print axioms five_seven_nine_nine_growing_tail
#print axioms actual_five_seven_nine_nine_fifth_le_twelve
