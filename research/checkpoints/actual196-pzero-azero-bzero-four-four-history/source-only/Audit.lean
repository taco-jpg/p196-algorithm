import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
set_option autoImplicit false

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) :
    columnSum d L 4=9 ∧ FourFourAncestry t L d :=
  actual_twelve_seven_four_four_history t L d hL can word

#print axioms actual_twelve_seven_four_four_history

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) : 10≤L :=
  actual_twelve_seven_four_four_width_ten t L d hL can word

#print axioms actual_twelve_seven_four_four_width_ten

example (t L : Nat) (d : Nat → Nat) :
    FourFourAncestry t L d =
  (
    ∃ e K f H w g N,
      SameNongrowingFourStep t L d e K [12,7,4,4] [6,3,12,1] ∧
      SameNongrowingFourStep (t-1) K e f H [6,3,12,1] [3,1,16,w] ∧
      SameNongrowingFourStep ((t-1)-1) H f g N [3,1,16,w] [1,10,17,9] ∧
      wordPrefix (columnSum g N) 5=[1,10,17,9,11]
  ) := by
  rfl

#print FourFourAncestry

