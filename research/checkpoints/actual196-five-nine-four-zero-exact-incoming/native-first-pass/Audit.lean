import P196.Actual196NongrowthAdjacency.FiveNineFourZeroExactIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroExactIncoming
set_option autoImplicit false
example (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,9,4,0,X])
    (choice : X=9 ∨ X=14) : IncomingHistory t L X d :=
  actual_five_nine_four_zero_fifth_incoming t L X d hL can word choice
#print axioms actual_five_nine_four_zero_fifth_incoming
