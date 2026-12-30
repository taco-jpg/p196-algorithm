import P196.UniformCapLeftTailDynamics.RootEightB581CommonC2OriginalFirstElevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveC2CoupledSameWord

/-! Attach the exact original c2 d2/d6 split to the original Q9 two-five
interface. The entire prior phase8 record, physical Q7 prefix, common
source-two records and old c2 data remain. The separate c6 continuation
is returned literally, with no imported four-thirteen or H0 premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581CommonPhaseTwoZeroSameWord
open B581CommonPhaseTwoSourceTwoSameWord B581CommonC2FirstElevenSameWord
open B581CommonC2OriginalFirstElevenSameWord
open B581CommonC6FirstTenSameWord B581C6CoupledQ9SameWord
open B581Q9TwoFiveCut B581Q9TwoFivePhaseEight
open B581Q9TwoFiveC2CoupledSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveC2OriginalSameWord

theorem closing_q9_two_five_c2_original_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U, Q 7=8::U ∧ PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10)) ∧
      ((∃ d, (d=2 ∨ d=6) ∧
        (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,d] ∧
        B581CommonCoupledResidual Q 2 ∧
        B581CommonPhaseTwoZeroResidual Q 2 ∧
        B581CommonPhaseTwoSourceTwoResidual Q 2 ∧
        C2PhaseFourSixResidual Q ((Q 7).drop 11) d ∧
        C2OriginalPhaseFourSixResidual Q ((Q 7).drop 11) d) ∨
       ((Q 7).take 9=[8,11,10,7,8,8,1,6,10] ∧
        C6PhaseFourSixResidual Q ((Q 7).drop 9) ∧
        C6TwelveActualData Q ((Q 7).drop 9))) := by
  have hOld := closing_q9_two_five_c2_coupled_cases Q B n hWhole hQ9Ten
  refine ⟨hOld.1,hOld.2.1,?_⟩
  rcases hOld.2.2 with hC2 | hC6
  · obtain ⟨d,hd,hQ7Eleven,hCommon,hZero,hSourceTwo,hOriginal⟩ := hC2
    obtain ⟨hNewWhole,hNewCommon,hNewZero,hNewSourceTwo,hNewOriginal,hRefined⟩ :=
      closing_q7_c2_original_first_eleven_cases Q B n d hd hWhole hQ7Eleven
    exact Or.inl ⟨d,hd,hQ7Eleven,hCommon,hZero,hSourceTwo,hOriginal,hRefined⟩
  · exact Or.inr hC6

#print axioms closing_q9_two_five_c2_original_cases
end B581Q9TwoFiveC2OriginalSameWord
end UniformCapLeftTailDynamics
