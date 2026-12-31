import P196.Actual196NongrowthAdjacency.PZeroAZeroAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAOne
open P196.Actual196NongrowthAdjacency.PZeroAZeroAncestry
set_option autoImplicit false

example
    (t L z r b c : Nat) (d : Nat → Nat)
    (history : AZeroThreeNongrowingHistory t L z r b c d) :
    PZeroPrevious t L z r 0 b c d :=
  azero_history_preserves_previous t L z r b c d history

#print axioms azero_history_preserves_previous

example
    (t L z r b c : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hz : z<2) (hb : b<2)
    (parent : PZeroPrevious t L z r 0 b c d) :
    PZeroPrevious t L z r 0 b c d ∧ AZeroThreeNongrowingHistory t L z r b c d :=
  refine_azero_previous t L z r b c d hL hz hb parent

#print axioms refine_azero_previous

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
      AZeroThreeNongrowingHistory (t-7) J7 z r b c e7 :=
  pzero_azero_three_predecessors t L J7 z r b c n7 e7 source

#print axioms pzero_azero_three_predecessors
