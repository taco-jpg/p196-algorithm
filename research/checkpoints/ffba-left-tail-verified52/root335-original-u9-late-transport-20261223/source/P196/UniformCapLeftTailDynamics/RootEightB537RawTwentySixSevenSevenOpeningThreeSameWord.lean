import P196.UniformCapLeftTailDynamics.RootEightB537OpeningFourteenTenThree
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenPhaseTwoTenSourceSameWord

/-! Use the SAME physical phase2 first pair3,1 or3,6 to sharpen the
original closing-source alternatives. Literal deficit3/state4 and all
complete remaining maps are preserved. SOURCE_ONLY_NATIVE_PENDING. -/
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
open B537OpeningSixteenFourteenExclusion B537OpeningFourteenTenThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenOpeningThreeSameWord

def OpeningSixteenTenThreeCases (X R : List Nat) (e : Nat) : Prop :=
  ∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) ∧
    ((X=4::6::13::9::3::3::T ∧ exitCarry T.reverse 1=1 ∧
      Terminal16State (3::(T++[10,13])) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
            10::3::e::R) ∨
     (X=8::12::7::9::8::T ∧ exitCarry T.reverse 1=0 ∧
      Terminal16State (T++[10,13]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
            14::10::3::e::R))

theorem opening_sixteen_ten_three_filter
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hCover : OpeningFifteenSixteenCases X (3::e::R) 10) :
    OpeningSixteenTenThreeCases X R e := by
  obtain ⟨C,hC,hCImage,hCases⟩ := hCover
  rcases hCases with ⟨hWord,hCr,hCTerminal,hMap⟩ |
    ⟨hWord,hCr,hCTerminal,hMap⟩
  · obtain ⟨T,hCWord,hT,hTImage,hTr,hMarked,hTail⟩ :=
      opening_four_zero_fourteen_ten_three_next C R e he hC hCImage hCr
        hCTerminal hMap
    have hFullWord : X=4::6::13::9::3::3::T := by rw [hWord,hCWord]
    exact ⟨T,hT,hTImage,Or.inl ⟨hFullWord,hTr,hMarked,hTail⟩⟩
  · exact ⟨C,hC,hCImage,Or.inr ⟨hWord,hCr,hCTerminal,hMap⟩⟩

def PhaseOneSixteenTenClosingThreeData (Q : Nat → List Nat) : Prop :=
  ∀ A : List Nat, Q 1=12::12::10::15::16::14::10::A →
    ∃ e C, (e=1 ∨ e=6) ∧ A=3::e::C ∧
      OpeningSixteenTenThreeCases (ClosingTail Q) C e

theorem closing_q11_raw_twenty_six_seven_seven_opening_three_same_word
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
      PhaseOneSixteenTenClosingThreeData Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData⟩ :=
    closing_q11_raw_twenty_six_seven_seven_phase2_ten_source_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNew : PhaseOneSixteenTenClosingThreeData Q := by
    intro A hPhysical
    obtain ⟨d,V,hd,hQ3Word,C,hC,hCImage,hSourceCases⟩ :=
      hSourceData A hPhysical
    have hHeadPair : ∃ e, (e=1 ∨ e=6) ∧ A=3::e::C := by
      rcases hSourceCases with hOne | hSix
      · exact ⟨1,Or.inl rfl,hOne.1⟩
      · exact ⟨6,Or.inr rfl,hSix.1⟩
    obtain ⟨e,he,hAWord⟩ := hHeadPair
    have hSixteenCover : OpeningFifteenSixteenCases (ClosingTail Q) A 10 := by
      rcases hRefined with ⟨D,hTwelve,hTwelveCover⟩ |
        ⟨z,D,hz,hSixteen,hCover⟩
      · have hBad := hTwelve.symm.trans hPhysical
        have hHead : (12:Nat)=16 :=
          (List.cons.inj (List.cons.inj (List.cons.inj
            (List.cons.inj (List.cons.inj hBad).2).2).2).2).1
        cases hHead
      · have hSame := hSixteen.symm.trans hPhysical
        have hLast : z::D=10::A :=
          (List.cons.inj (List.cons.inj (List.cons.inj
            (List.cons.inj (List.cons.inj (List.cons.inj hSame).2).2).2).2).2).2
        have hZ : z=10 := (List.cons.inj hLast).1
        have hD : D=A := (List.cons.inj hLast).2
        simpa only [hZ,hD] using hCover
    have hCover : OpeningFifteenSixteenCases (ClosingTail Q) (3::e::C) 10 := by
      simpa only [hAWord] using hSixteenCover
    exact ⟨e,C,he,hAWord,opening_sixteen_ten_three_filter
      (ClosingTail Q) C e he hCover⟩
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hNew⟩

#print axioms opening_sixteen_ten_three_filter
#print axioms closing_q11_raw_twenty_six_seven_seven_opening_three_same_word
end B537RawTwentySixSevenSevenOpeningThreeSameWord
end UniformCapLeftTailDynamics
