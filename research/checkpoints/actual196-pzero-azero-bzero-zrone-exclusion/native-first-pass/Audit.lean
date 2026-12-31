import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
set_option autoImplicit false

example
    (t L c : Nat) (d : Nat → Nat) (hL : 4≤L) (hC : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,6,7+9*c]) :
    columnSum d L 4=18-9*c :=
  actual_twelve_seven_six_seven_plus_fifth t L c d hL hC can word

#print axioms actual_twelve_seven_six_seven_plus_fifth

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 1 1 n0 n4 0 0 c n7) : False :=
  seven_step_pzero_azero_bzero_zrone_impossible t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 n0 n4 c n7 history

#print axioms seven_step_pzero_azero_bzero_zrone_impossible

