import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoThreeFourFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenOpeningSixteenSameWord

/-! The SAME physical Q1 sixteen-fourteen-ten alternative forces the
positive earlier Q3 branch. Other physical Q1 alternatives and all
existing opening-map records remain. SOURCE_ONLY_NATIVE_PENDING. -/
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
open B537PhaseTwoThreeFourFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenPhaseTwoTenEarlier

def PhaseOneSixteenTenEarlierImplication (Q : Nat → List Nat) : Prop :=
  ∀ A : List Nat, Q 1=12::12::10::15::16::14::10::A →
    SevenSevenPositiveEarlierData Q

theorem closing_q11_raw_twenty_six_seven_seven_phase2_ten_earlier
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
      PhaseOneSixteenTenEarlierImplication Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined⟩ :=
    closing_q11_raw_twenty_six_seven_seven_opening_sixteen_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNew : PhaseOneSixteenTenEarlierImplication Q := by
    intro A hPhysical
    obtain ⟨U,hQWord,hPositive⟩ := hFifteen
    obtain ⟨T,hT,hTImage,hForward,hCases⟩ := hPositive
    have hEquality := hQWord.symm.trans hPhysical
    have hUTarget : U=16::14::10::A :=
      (List.cons.inj (List.cons.inj
        (List.cons.inj (List.cons.inj hEquality).2).2).2).2
    rcases hCases with hFirst | hSecond | hThirdCase
    · have hBad := hFirst.1.symm.trans hUTarget
      have hHead : (12:Nat)=16 := (List.cons.inj hBad).1
      cases hHead
    · have hSame := hSecond.1.symm.trans hUTarget
      have hTail : T=A :=
        (List.cons.inj (List.cons.inj (List.cons.inj hSame).2).2).2
      have hA : bounded A := by simpa only [hTail] using hT
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
        simpa only [hTail] using hTImage
      have hAr : exitCarry A.reverse 0=0 := by
        simpa only [hTail] using hSecond.2.1
      have hATerminal : Terminal16State (A++[10]) 3 := by
        simpa only [hTail] using hSecond.2.2.1
      have hMap : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=
            (Q 3).drop 7++[16] := by
        simpa only [hTail] using hSecond.2.2.2
      exact phase2_three_zero_earlier_positive Q A hEarlier hA hAImage hAr
        hATerminal hMap
    · have hBad := hThirdCase.1.symm.trans hUTarget
      have hHead : (14:Nat)=10 :=
        (List.cons.inj (List.cons.inj (List.cons.inj hBad).2).2).1
      cases hHead
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_phase2_ten_earlier
end B537RawTwentySixSevenSevenPhaseTwoTenEarlier
end UniformCapLeftTailDynamics
