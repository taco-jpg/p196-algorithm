import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixPhaseFourTarget
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourC6SeventeenBoundary
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourDoubleTenThirteenTwelveExclusion

/-! Exclude the original H0/U6 alternative through its SAME phase4
predecessor. Both complete phase4 boundary arms are discharged.
The final theorem preserves the original five guards and H0 record.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581PhaseSixC6TwelveElevenNineCut
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroSixSameWord
open B581Row107ZeroSixPhaseFourTarget B581PhaseFourC6SeventeenBoundary
open B581PhaseFourDoubleTenThirteenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroSixExclusionSameWord

theorem zero_six_data_impossible
    (Q : Nat → List Nat) (B : List Nat) (hSix : ZeroSixData Q B) :
    False := by
  obtain ⟨V,Z,hQ5,hQ3,hC6⟩ := zero_six_same_word_phase4_target Q B hSix
  obtain ⟨P,a,W,s,k,hKWord,hPState,hPMap,hPScan,hVWord,hCases,
      hWState,hWMap,hWScan⟩ := hC6.1
  have hPWord : P=17::10::10::13::12::Z :=
    (List.cons.inj hKWord).2.symm
  rcases hCases with hThirteen | hEighteen
  · have hWFour : Terminal16State W 4 := by
      simpa only [hThirteen.1,Nat.reduceSub] using hWState
    have hWTarget :
        AlignedPaddedState W (17::((10::10::13::12::Z)++[10])) 1 1 1 8 4 1 := by
      simpa only [hPWord,hThirteen.2.1,List.cons_append] using hWMap
    obtain ⟨A,hWWord,hLiteral,hAMap,hAImage,hAExact⟩ :=
      phase4_terminal_four_seventeen_boundary W (10::10::13::12::Z)
        hWFour hWTarget
    exact phase4_excess_four_ten_ten_thirteen_twelve_impossible A Z hLiteral
      (by simpa only [List.cons_append] using hAMap) hAImage
      (by simpa only [List.cons_append] using hAExact)
  · have hWNine : Terminal16State W 9 := by
      simpa only [hEighteen.1,Nat.reduceSub] using hWState
    have hWTarget :
        AlignedPaddedState W (17::((10::10::13::12::Z)++[10])) 1 1 1 8 4 0 := by
      simpa only [hPWord,hEighteen.2.1,List.cons_append] using hWMap
    have hWExact : paddedScan (aligned W 1 1) 1 1
        (7+exitCarry (aligned W 1 1).reverse 1) 4=
          17::((10::10::13::12::Z)++[10]) := by
      simpa only [hPWord,hEighteen.2.2,Nat.reduceSub,List.cons_append] using hWScan
    obtain ⟨A,hWWord,hLiteral,hAState,hAMap,hAExact⟩ :=
      phase4_terminal_nine_seventeen_boundary W (10::10::13::12::Z)
        hWNine hWTarget hWExact
    exact phase4_terminal_ten_ten_thirteen_twelve_impossible A Z hAState
      (by simpa only [List.cons_append] using hAMap)
      (by simpa only [List.cons_append] using hAExact)

theorem closing_b581_row107_zero_four_nine_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U → (U.headD 0=4 ∨ U.headD 0=9) := by
  obtain ⟨_,hBase,hCases⟩ := closing_b581_row107_zero_six_cases
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hWhole,hBase,?_⟩
  rcases hCases with ⟨U0,hU0,hHeads⟩ | hSix
  · intro U hU
    have hIdentity : U=U0 := (List.cons.inj (hU.symm.trans hU0)).2
    simpa only [hIdentity] using hHeads
  · exact False.elim (zero_six_data_impossible Q B hSix)

#print axioms zero_six_data_impossible
#print axioms closing_b581_row107_zero_four_nine_cases
end B581Row107ZeroSixExclusionSameWord
end UniformCapLeftTailDynamics
