import P196.Actual196NongrowthAdjacency.TenFifteenNineNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.TenFifteenNineNineHighFifth
set_option autoImplicit false
example
    (X : Nat) (hX : X=7 ∨ X=8) (s : List Nat)
    (raw : NoOverflow [10,15,9,9,X] s 0 0) :
    s=[5,7,9,9,10+X/2] ∨
    s=[5,7,9,14,10+(X-1)/2] ∨
    s=[5,7,14,14,(X-1)/2] := ten_fifteen_nine_nine_fifth_sources X hX s raw
example
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,15,9,9,X])
    (choice : X=7 ∨ X=8) : IncomingHistory t L X d :=
  actual_ten_fifteen_nine_nine_high_fifth_incoming t L X d hL can word choice
#print IncomingHistory
#print axioms ten_fifteen_nine_nine_fifth_sources
#print axioms actual_ten_fifteen_nine_nine_high_fifth_incoming
