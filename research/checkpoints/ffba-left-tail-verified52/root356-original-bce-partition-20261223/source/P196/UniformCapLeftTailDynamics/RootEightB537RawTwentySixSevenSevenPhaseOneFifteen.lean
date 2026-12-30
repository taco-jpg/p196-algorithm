import P196.UniformCapLeftTailDynamics.RootEightB537OpeningElevenSixTenTenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenPhaseOneSameWord

/-! Remove the phase1 fourth11 alternative in the SAME raw26 seven-seven
parent. The needed remaining-target nonemptiness follows from the
existing physical phase2 forward exit0, rather than a new caller premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537RawTwentySixSevenSevenEarlierSameWord B537PhaseTwoEightSixTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537RawTwentySixSevenSevenPhaseOneSameWord B537OpeningElevenSixTenTenExclusion
namespace B537RawTwentySixSevenSevenPhaseOneFifteen

theorem closing_q11_raw_twenty_six_seven_seven_phase1_fifteen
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
      ThirdTenthPairData Q ∧ SevenSevenEarlierData Q ∧
      PhaseTwoEightSixTwoCases (Q 1) ((Q 3).drop 7++[16]) ∧
      ∃ U, Q 1=12::12::10::15::U ∧
        PositiveNineEightSixTwoCases U ((Q 3).drop 7++[16]) := by
  have hCurrent := closing_q11_raw_twenty_six_seven_seven_phase1_same_word
    Q B n hWhole hPrefix hThird hSeven
  have hNew : ∃ U, Q 1=12::12::10::15::U ∧
      PositiveNineEightSixTwoCases U ((Q 3).drop 7++[16]) := by
    have hCases := hCurrent.2.2.2.2.2.2.2
    rcases hCases with ⟨U,hQ1Word,hZero⟩ | hPositive
    · obtain ⟨A,hUWord,hA,hAImage,hAForward,hAr,hATerminal,hMap⟩ := hZero
      have hAne : A≠[] := by
        intro he
        simp only [he,exitCarry] at hAForward
      have hFullWord : Q 1=12::12::10::11::6::10::10::A := by
        rw [hQ1Word,hUWord]
      have hOpening := hWhole.2
      exact False.elim (opening_twelve_twelve_ten_eleven_six_ten_ten_impossible
        (ClosingTail Q) A hAne hOpening.source_bounded hOpening.image_bounded
        hOpening.source_reverse hOpening.source_terminal
        (hOpening.same_one_map.trans hFullWord))
    · exact hPositive
  exact ⟨hWhole,hCurrent.2.1,hCurrent.2.2.1,hCurrent.2.2.2.1,
    hCurrent.2.2.2.2.1,hCurrent.2.2.2.2.2.1,hCurrent.2.2.2.2.2.2.1,
    hCurrent.2.2.2.2.2.2.2,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_phase1_fifteen
end B537RawTwentySixSevenSevenPhaseOneFifteen
end UniformCapLeftTailDynamics
