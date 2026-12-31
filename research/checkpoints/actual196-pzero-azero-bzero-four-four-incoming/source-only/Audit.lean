import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncomingScalar
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourIncoming
set_option autoImplicit false

example
    (t L : Nat) (d e : Nat → Nat) (K u x : Nat)
    (f : Nat → Nat) (H W n : Nat)
    (history : SelectedIncoming t L d e K u x f H W n) :
    OneTenHighGrowingPrevious t L 0 9 d ∧
    AZeroTenPrevious (t-1) K 0 u x e :=
  selected_incoming_preserves_accepted t L d e K u x f H W n history

#print axioms selected_incoming_preserves_accepted

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,10,17,9,11]) :
    IncomingFourFourHistory t L d :=
  actual_one_ten_seventeen_nine_eleven_incoming t L d hL can word

#print axioms actual_one_ten_seventeen_nine_eleven_incoming

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) :
    columnSum d L 4=9 ∧ 10≤L ∧ FourFourAncestry t L d ∧
    ExtendedFourFourAncestry t L d :=
  actual_twelve_seven_four_four_extended_history t L d hL can word

#print axioms actual_twelve_seven_four_four_extended_history

#print SelectedIncoming

#print IncomingFourFourHistory

#print ExtendedFourFourAncestry

