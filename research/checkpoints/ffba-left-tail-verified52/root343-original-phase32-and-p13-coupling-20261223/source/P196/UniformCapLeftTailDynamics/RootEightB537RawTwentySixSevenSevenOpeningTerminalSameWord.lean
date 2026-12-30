import P196.UniformCapLeftTailDynamics.RootEightB537OpeningOneThreeSmall
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenOpeningThreeSameWord

/-! Preserve the two different literal terminal markers after binding
the SAME phase2 first pair. The second closing family forces target1
and keeps excess10/state0. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537RawTwentySixSevenSevenEarlierSameWord B537PhaseTwoEightSixTwo
open B537RawTwentySixSevenSevenOpeningNextSameWord
open B537RawTwentySixSevenSevenOpeningSixteenSameWord
open B537PhaseTwoThreeFourFiveExclusion B537PhaseTwoThreeEightTen
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSevenSevenPhaseTwoTenSourceSameWord
open B537RawTwentySixSevenSevenOpeningThreeSameWord B537OpeningOneThreeSmall
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenOpeningTerminalSameWord

def OpeningSixteenTenTerminalFamilies (X R : List Nat) (e : Nat) : Prop :=
  (∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) ∧
    X=4::6::13::9::3::3::T ∧ exitCarry T.reverse 1=1 ∧
    Terminal16State (3::(T++[10,13])) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
          10::3::e::R) ∨
  (e=1 ∧ ∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
    X=8::12::7::9::8::3::11::9::10::T ∧ exitCarry T.reverse 1=0 ∧
    Terminal16State (10::(T++[10,13])) 0 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R)

theorem opening_sixteen_ten_terminal_families
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hCover : OpeningSixteenTenThreeCases X R e) :
    OpeningSixteenTenTerminalFamilies X R e := by
  obtain ⟨C,hC,hCImage,hCases⟩ := hCover
  rcases hCases with ⟨hWord,hCr,hMarked,hMap⟩ |
    ⟨hWord,hCr,hCTerminal,hMap⟩
  · exact Or.inl ⟨C,hC,hCImage,hWord,hCr,hMarked,hMap⟩
  · obtain ⟨heOne,T,hCWord,hT,hTImage,hTr,hMarked,hTail⟩ :=
      opening_one_fourteen_ten_three_small C R e he hC hCImage hCr
        hCTerminal hMap
    have hFullWord : X=8::12::7::9::8::3::11::9::10::T := by
      rw [hWord,hCWord]
    exact Or.inr ⟨heOne,T,hT,hTImage,hFullWord,hTr,hMarked,hTail⟩

def PhaseOneSixteenTenClosingTerminalData (Q : Nat → List Nat) : Prop :=
  ∀ A : List Nat, Q 1=12::12::10::15::16::14::10::A →
    ∃ e C, (e=1 ∨ e=6) ∧ A=3::e::C ∧
      OpeningSixteenTenTerminalFamilies (ClosingTail Q) C e

theorem closing_q11_raw_twenty_six_seven_seven_opening_terminal_same_word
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
      SevenSevenOpeningNextData Q ∧ SevenSevenOpeningRefinedData Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧ PhaseOneSixteenTenSourceData Q ∧
      PhaseOneSixteenTenClosingThreeData Q ∧
      PhaseOneSixteenTenClosingTerminalData Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hClosingThree⟩ :=
    closing_q11_raw_twenty_six_seven_seven_opening_three_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNew : PhaseOneSixteenTenClosingTerminalData Q := by
    intro A hPhysical
    obtain ⟨e,C,he,hAWord,hCover⟩ := hClosingThree A hPhysical
    exact ⟨e,C,he,hAWord,
      opening_sixteen_ten_terminal_families (ClosingTail Q) C e he hCover⟩
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hClosingThree,hNew⟩

#print axioms opening_sixteen_ten_terminal_families
#print axioms closing_q11_raw_twenty_six_seven_seven_opening_terminal_same_word
end B537RawTwentySixSevenSevenOpeningTerminalSameWord
end UniformCapLeftTailDynamics
