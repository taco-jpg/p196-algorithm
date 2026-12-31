import P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
import P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion

/-! SOURCE_ONLY_UNCOMPILED. Combine the two exact branch reductions without
changing the original SevenStepFrame or the original SixteenStepReturn. -/
namespace P196.Actual196NongrowthAdjacency.TwoFourteenPZeroReduction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenEighteenDescent
open P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
open P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
set_option autoImplicit false
set_option Elab.async false

theorem seven_step_return_or_pzero
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      (SixteenStepReturn t L ∨ p=0) := by
  have reduced := (seven_step_return_or_two_residuals t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history).2
  refine ⟨history,?_⟩
  rcases reduced with strict | pZero | ⟨pOne,zZero,rOne⟩
  · exact Or.inl strict
  · exact Or.inr pZero
  · exact False.elim (seven_step_one_zero_impossible t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history pOne zZero rOne)

theorem seven_step_pone_strict_return
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (pOne : p=1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ SixteenStepReturn t L := by
  have reduced := (seven_step_return_or_pzero t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history).2
  refine ⟨history,?_⟩
  rcases reduced with strict | pZero
  · exact strict
  · omega

#print axioms seven_step_return_or_pzero
#print axioms seven_step_pone_strict_return
end P196.Actual196NongrowthAdjacency.TwoFourteenPZeroReduction
