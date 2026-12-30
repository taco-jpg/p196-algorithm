import P196.UniformCapLeftTailDynamics.RootEightB537OpeningFifteenLargeNext
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenPhaseOneFifteen

/-! Attach the correlated opening-source cover to the SAME raw26
seven-seven parent. The phase1 word and all earlier phase2/4/6/8/10
records remain available. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537RawTwentySixSevenSevenEarlierSameWord B537PhaseTwoEightSixTwo
open B537RawTwentySixSevenSevenPhaseOneFifteen B537OpeningFifteenLargeNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenOpeningNextSameWord

def SevenSevenOpeningNextData (Q : Nat → List Nat) : Prop :=
  ∃ d R, (d=12 ∨ d=16) ∧ Q 1=12::12::10::15::d::R ∧ R≠[] ∧
    OpeningFifteenLargeNextCases (ClosingTail Q) R d

theorem closing_q11_raw_twenty_six_seven_seven_opening_next_same_word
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
      (∃ U, Q 1=12::12::10::15::U ∧
        PositiveNineEightSixTwoCases U ((Q 3).drop 7++[16])) ∧
      SevenSevenOpeningNextData Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,hFifteen⟩ :=
    closing_q11_raw_twenty_six_seven_seven_phase1_fifteen
      Q B n hWhole hPrefix hThird hSeven
  have hNew : SevenSevenOpeningNextData Q := by
    obtain ⟨U,hQWord,hPositive⟩ := hFifteen
    obtain ⟨A,hA,hAImage,hForward,hCases⟩ := hPositive
    have hTarget : ∃ d R, (d=12 ∨ d=16) ∧ R≠[] ∧
        Q 1=12::12::10::15::d::R := by
      rcases hCases with hFirst | hSecond | hThirdCase
      · refine ⟨12,4::10::A,Or.inl rfl,by intro he; cases he,?_⟩
        rw [hQWord,hFirst.1]
      · refine ⟨16,14::10::A,Or.inr rfl,by intro he; cases he,?_⟩
        rw [hQWord,hSecond.1]
      · refine ⟨16,14::14::A,Or.inr rfl,by intro he; cases he,?_⟩
        rw [hQWord,hThirdCase.1]
    obtain ⟨d,R,hd,hR,hQFull⟩ := hTarget
    have hOpening := hWhole.2
    exact ⟨d,R,hd,hQFull,hR,
      opening_twelve_twelve_ten_fifteen_large_next (ClosingTail Q) R d hd hR
        hOpening.source_bounded hOpening.image_bounded hOpening.source_reverse
        hOpening.source_terminal (hOpening.same_one_map.trans hQFull)⟩
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,hFifteen,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_opening_next_same_word
end B537RawTwentySixSevenSevenOpeningNextSameWord
end UniformCapLeftTailDynamics
