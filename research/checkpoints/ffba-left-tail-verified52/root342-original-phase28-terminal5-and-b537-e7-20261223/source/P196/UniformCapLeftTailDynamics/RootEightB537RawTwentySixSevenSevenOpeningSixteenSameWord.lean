import P196.UniformCapLeftTailDynamics.RootEightB537OpeningSixteenFourteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenOpeningNextSameWord

/-! Remove the positive terminal9 closing-source family for the SAME
two fourth15/sixteen phase1 words. The twelve alternative remains
explicit and no new caller guard is introduced. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537RawTwentySixSevenSevenEarlierSameWord B537PhaseTwoEightSixTwo
open B537OpeningFifteenLargeNext B537OpeningSixteenFourteenExclusion
open B537RawTwentySixSevenSevenOpeningNextSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenOpeningSixteenSameWord

def SevenSevenOpeningRefinedData (Q : Nat → List Nat) : Prop :=
  (∃ A, Q 1=12::12::10::15::12::4::10::A ∧
    OpeningFifteenLargeNextCases (ClosingTail Q) (4::10::A) 12) ∨
  (∃ z A, (z=10 ∨ z=14) ∧ Q 1=12::12::10::15::16::14::z::A ∧
    OpeningFifteenSixteenCases (ClosingTail Q) A z)

theorem closing_q11_raw_twenty_six_seven_seven_opening_sixteen_same_word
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
      SevenSevenOpeningNextData Q ∧ SevenSevenOpeningRefinedData Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening⟩ :=
    closing_q11_raw_twenty_six_seven_seven_opening_next_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNew : SevenSevenOpeningRefinedData Q := by
    obtain ⟨U,hQWord,hPositive⟩ := hFifteen
    obtain ⟨A,hA,hAImage,hForward,hCases⟩ := hPositive
    have hAne : A≠[] := by
      intro he
      simp only [he,exitCarry] at hForward
    obtain ⟨d,R,hd,hQFull,hR,hCover⟩ := hOpening
    have hPeel : ∀ E : List Nat, Q 1=12::12::10::15::E → d::R=E := by
      intro E hE
      have hEquality := hQFull.symm.trans hE
      exact (List.cons.inj (List.cons.inj
        (List.cons.inj (List.cons.inj hEquality).2).2).2).2
    rcases hCases with hFirst | hSecond | hThirdCase
    · have hWord : Q 1=12::12::10::15::12::4::10::A := by
        rw [hQWord,hFirst.1]
      have hTail := hPeel (12::4::10::A) hWord
      have hD : d=12 := (List.cons.inj hTail).1
      have hRWord : R=4::10::A := (List.cons.inj hTail).2
      have hCover' : OpeningFifteenLargeNextCases (ClosingTail Q) (4::10::A) 12 := by
        simpa only [hD,hRWord] using hCover
      exact Or.inl ⟨A,hWord,hCover'⟩
    · have hWord : Q 1=12::12::10::15::16::14::10::A := by
        rw [hQWord,hSecond.1]
      have hTail := hPeel (16::14::10::A) hWord
      have hD : d=16 := (List.cons.inj hTail).1
      have hRWord : R=14::10::A := (List.cons.inj hTail).2
      have hCover' : OpeningFifteenLargeNextCases (ClosingTail Q) (14::10::A) 16 := by
        simpa only [hD,hRWord] using hCover
      exact Or.inr ⟨10,A,Or.inl rfl,hWord,
        opening_fifteen_sixteen_filter (ClosingTail Q) A 10
          (Or.inl rfl) hAne hCover'⟩
    · have hWord : Q 1=12::12::10::15::16::14::14::A := by
        rw [hQWord,hThirdCase.1]
      have hTail := hPeel (16::14::14::A) hWord
      have hD : d=16 := (List.cons.inj hTail).1
      have hRWord : R=14::14::A := (List.cons.inj hTail).2
      have hCover' : OpeningFifteenLargeNextCases (ClosingTail Q) (14::14::A) 16 := by
        simpa only [hD,hRWord] using hCover
      exact Or.inr ⟨14,A,Or.inr rfl,hWord,
        opening_fifteen_sixteen_filter (ClosingTail Q) A 14
          (Or.inr rfl) hAne hCover'⟩
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_opening_sixteen_same_word
end B537RawTwentySixSevenSevenOpeningSixteenSameWord
end UniformCapLeftTailDynamics
