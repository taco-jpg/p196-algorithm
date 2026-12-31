
import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourResiduals
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourResiduals

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7 ∧
    PZeroActualSource t L J7 z r 0 0 c n7 e7 ∧ BZeroResidualBits z r c :=
  seven_step_pzero_azero_bzero_residual_bits t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 history

#print axioms seven_step_pzero_azero_bzero_residual_bits

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 0 0 c n7 ∧
    PZeroActualSource t L J7 z r 0 0 c n7 e7 ∧
    BZeroResidualWords (columnSum e7 J7) :=
  seven_step_pzero_azero_bzero_four_source_words t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 z r n0 n4 c n7 history

#print axioms seven_step_pzero_azero_bzero_four_source_words

#print BZeroResidualBits
#print BZeroResidualWords
