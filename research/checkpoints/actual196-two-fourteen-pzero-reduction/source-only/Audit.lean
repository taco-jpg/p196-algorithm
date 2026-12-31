import P196.Actual196NongrowthAdjacency.TwoFourteenPZeroReduction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenEighteenDescent
open P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
open P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
open P196.Actual196NongrowthAdjacency.TwoFourteenPZeroReduction
set_option autoImplicit false

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      (SixteenStepReturn t L ∨ p=0) :=
  seven_step_return_or_pzero t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history

#print axioms seven_step_return_or_pzero

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (pOne : p=1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ SixteenStepReturn t L :=
  seven_step_pone_strict_return t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history pOne

#print axioms seven_step_pone_strict_return
