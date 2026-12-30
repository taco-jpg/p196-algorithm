import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourSevenSevenContinuations
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdCorrelatedPairs

/-! Attach the new earlier-phase restriction to the SAME raw26 parent
and its physical Q5 prefix ending7,7. The original phase2 alternatives
and all phase6/8/10 maps remain in the returned data.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537PhaseFourSevenTwelveNine B537PhaseFourSevenSevenContinuations
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenEarlierSameWord

def SevenSevenEarlierData (Q : Nat → List Nat) : Prop :=
  ∃ X U, Q 3=10::12::8::5::X ∧
    ((X=8::6::2::4::5::U ∧
      ZeroTwoSevenSevenCases U ((Q 5).drop 11++[10])) ∨
     (X=8::6::2::8::10::U ∧
      PositiveThreeSevenSevenCases U ((Q 5).drop 11++[10])))

theorem closing_q11_raw_twenty_six_seven_seven_earlier_same_word
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ SevenSevenEarlierData Q := by
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  have hNew : SevenSevenEarlierData Q := by
    obtain ⟨X,hQ3Word,hX,hImage,hReverse,hTerminal,hMap⟩ := hCurrent.2.1
    have hQ5Word :
        Q 5=3::7::13::9::8::10::7::12::9::7::7::(Q 5).drop 11 := by
      simpa only [hSeven,List.cons_append,List.nil_append] using
        (List.take_append_drop 11 (Q 5)).symm
    have hDrop5 :
        (Q 5).drop 4=8::10::7::12::9::7::7::(Q 5).drop 11 := by
      simpa only [List.drop_succ_cons,List.drop_zero] using
        congrArg (fun xs : List Nat => xs.drop 4) hQ5Word
    have hTarget :
        (Q 5).drop 4++[10]=8::10::7::12::9::7::7::((Q 5).drop 11++[10]) := by
      rw [hDrop5]
      rfl
    have hRest : (Q 5).drop 11++[10]≠[] := by
      intro he
      have hl := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    obtain ⟨U,hU,hCases⟩ :=
      phase4_eight_ten_seven_twelve_nine X (7::7::((Q 5).drop 11++[10]))
        (by intro he; cases he) hX hImage hReverse hTerminal (hMap.trans hTarget)
    rcases hCases with ⟨hWord,hUImage,hUr,hUTerminal,hCut⟩ |
      ⟨hWord,hUImage,hUr,hUTerminal,hCut⟩ |
      ⟨hWord,hUImage,hUr,hUTerminal,hCut⟩
    · exact ⟨X,U,hQ3Word,Or.inl ⟨hWord,
        phase4_zero_terminal_two_seven_seven U ((Q 5).drop 11++[10])
          hRest hU hUImage hUr hUTerminal hCut⟩⟩
    · exact ⟨X,U,hQ3Word,Or.inr ⟨hWord,
        phase4_positive_terminal_three_seven_seven U ((Q 5).drop 11++[10])
          hRest hU hUImage hUr hUTerminal hCut⟩⟩
    · exact False.elim (phase4_zero_terminal_eight_seven_impossible
        U (7::((Q 5).drop 11++[10])) (by intro he; cases he)
        hU hUImage hUr hUTerminal hCut)
  exact ⟨hWhole,hCurrent.2.1,hCurrent.2.2.1,hCurrent.2.2.2.1,
    hCurrent.2.2.2.2.1,hCurrent.2.2.2.2.2,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_earlier_same_word
end B537RawTwentySixSevenSevenEarlierSameWord
end UniformCapLeftTailDynamics
