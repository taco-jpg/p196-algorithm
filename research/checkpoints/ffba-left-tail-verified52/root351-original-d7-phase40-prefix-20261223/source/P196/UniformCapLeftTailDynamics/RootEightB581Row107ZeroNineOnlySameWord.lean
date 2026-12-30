import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroFourExclusionSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineDoubleNineSameWord

/-! Attach the surviving complete U9 history under the original five guards.
The whole parent, original n and all prior records remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroFourExclusionSameWord B581Row107ZeroNineDoubleNineSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineOnlySameWord

theorem closing_b581_row107_zero_nine_data_only
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineDoubleNineData Q B := by
  have hNine := closing_b581_row107_zero_nine_only
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOld := closing_b581_row107_zero_nine_double_nine_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  rcases hOld.2.2 with ⟨U,hU,hSmall⟩ | hData
  · have hHead : U.headD 0=9 := hNine.2.2 U hU
    rcases hSmall with hFour | hSix <;> omega
  · exact ⟨hOld.1,hOld.2.1,hData⟩

#print axioms closing_b581_row107_zero_nine_data_only
end B581Row107ZeroNineOnlySameWord
end UniformCapLeftTailDynamics
