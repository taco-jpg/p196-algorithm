import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoOneNineHead
import P196.UniformCapLeftTailDynamics.RootEightB537OpeningExcessZeroNine
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenOpeningTerminalSameWord

/-! Join the SAME physical phase2 source C with the complete closing
excess map into C. The resulting two cases retain both source words,
both literal terminal boundaries and both complete maps.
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
open B537RawTwentySixSevenSevenOpeningNextSameWord
open B537RawTwentySixSevenSevenOpeningSixteenSameWord
open B537PhaseTwoThreeFourFiveExclusion B537PhaseTwoThreeEightTen
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSevenSevenPhaseTwoTenSourceSameWord
open B537RawTwentySixSevenSevenOpeningThreeSameWord
open B537RawTwentySixSevenSevenOpeningTerminalSameWord
open B537PhaseTwoOneNineHead B537OpeningExcessZeroNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSecondOpeningCoupledSameWord

def SecondOpeningCoupledData (X C R : List Nat) (d : Nat) : Prop :=
  ∃ D, bounded D ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) ∧
    exitCarry D.reverse 0=1 ∧
    ((d=10 ∧ C=9::10::D ∧ Terminal16State (D++[10]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R ∧
      ExcessZeroNineSmallCases X D 10) ∨
     (d=14 ∧ C=9::12::D ∧ Terminal16State (D++[10]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R ∧
      ExcessZeroNineSmallCases X D 12))

theorem second_opening_phase2_coupled
    (X C R : List Nat) (d : Nat) (hd : d=10 ∨ d=14)
    (hC : bounded C)
    (hCImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 0))
    (hCr : exitCarry C.reverse 0=1)
    (hCTerminal : Terminal16State (C++[10]) 1)
    (hCMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned C 0 0).reverse 0) 8=
        12::d::R)
    (hX : bounded X)
    (hXImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hXr : exitCarry X.reverse 1=0)
    (hMarked : Terminal16State (10::(X++[10,13])) 0)
    (hXMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=C) :
    SecondOpeningCoupledData X C R d := by
  obtain ⟨D,hD,hDImage,hDr,hCases⟩ :=
    phase2_one_positive_twelve_next C R d hd hC hCImage hCr hCTerminal hCMap
  have hDne : D≠[] := by
    intro hNil
    simp only [hNil,List.reverse_nil,exitCarry] at hDr
  rcases hCases with ⟨hdTen,hCWord,hDTerminal,hDMap⟩ |
    ⟨hdFourteen,hCWord,hDTerminal,hDMap⟩
  · have hOpening := opening_excess_zero_nine_small X D 10
      (Or.inl rfl) hDne hX hXImage hXr hMarked (hXMap.trans hCWord)
    exact ⟨D,hD,hDImage,hDr,Or.inl ⟨hdTen,hCWord,hDTerminal,hDMap,hOpening⟩⟩
  · have hOpening := opening_excess_zero_nine_small X D 12
      (Or.inr rfl) hDne hX hXImage hXr hMarked (hXMap.trans hCWord)
    exact ⟨D,hD,hDImage,hDr,Or.inr
      ⟨hdFourteen,hCWord,hDTerminal,hDMap,hOpening⟩⟩

def PhaseOneSixteenTenSecondCoupledData (Q : Nat → List Nat) : Prop :=
  ∀ A : List Nat, Q 1=12::12::10::15::16::14::10::A →
    (∃ e C, (e=1 ∨ e=6) ∧ A=3::e::C ∧
      ∃ T, bounded T ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) ∧
        ClosingTail Q=4::6::13::9::3::3::T ∧ exitCarry T.reverse 1=1 ∧
        Terminal16State (3::(T++[10,13])) 4 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0 0
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
              10::3::e::C) ∨
    (∃ d V C T, (d=10 ∨ d=14) ∧
      Q 3=10::12::8::5::8::6::2::8::10::12::d::V ∧ A=3::1::C ∧
      ClosingTail Q=8::12::7::9::8::3::11::9::10::T ∧
      SecondOpeningCoupledData T C (V++[16]) d)

theorem closing_q11_raw_twenty_six_second_opening_coupled_same_word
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
      PhaseOneSixteenTenClosingTerminalData Q ∧
      PhaseOneSixteenTenSecondCoupledData Q := by
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hClosingThree,
    hClosingTerminal⟩ :=
    closing_q11_raw_twenty_six_seven_seven_opening_terminal_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNew : PhaseOneSixteenTenSecondCoupledData Q := by
    intro A hPhysical
    obtain ⟨e,C,he,hAWord,hFamilies⟩ := hClosingTerminal A hPhysical
    rcases hFamilies with hFirst | hSecond
    · exact Or.inl ⟨e,C,he,hAWord,hFirst⟩
    · obtain ⟨heOne,T,hT,hTImage,hClosingWord,hTr,hTMarked,hTMap⟩ := hSecond
      have hAOne : A=3::1::C := by simpa only [heOne] using hAWord
      obtain ⟨d,V,hd,hQ3Word,E,hE,hEImage,hECases⟩ := hSourceData A hPhysical
      rcases hECases with hOne | hSix
      · have hSame := hOne.1.symm.trans hAOne
        have hEC : E=C := (List.cons.inj (List.cons.inj hSame).2).2
        have hC : bounded C := by simpa only [hEC] using hE
        have hCImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) := by
          simpa only [hEC] using hEImage
        have hCr : exitCarry C.reverse 0=1 := by
          simpa only [hEC] using hOne.2.1
        have hCTerminal : Terminal16State (C++[10]) 1 := by
          simpa only [hEC] using hOne.2.2.1
        have hCMap : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) 0 0
            (3+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned C 0 0).reverse 0) 8=
                12::d::(V++[16]) := by
          simpa only [hEC] using hOne.2.2.2
        exact Or.inr ⟨d,V,C,T,hd,hQ3Word,hAOne,hClosingWord,
          second_opening_phase2_coupled T C (V++[16]) d hd
            hC hCImage hCr hCTerminal hCMap
            hT hTImage hTr hTMarked hTMap⟩
      · have hBad := hSix.1.symm.trans hAOne
        have hHead : (6:Nat)=1 := (List.cons.inj (List.cons.inj hBad).2).1
        cases hHead
  exact ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hClosingThree,
    hClosingTerminal,hNew⟩

#print axioms second_opening_phase2_coupled
#print axioms closing_q11_raw_twenty_six_second_opening_coupled_same_word
end B537RawTwentySixSecondOpeningCoupledSameWord
end UniformCapLeftTailDynamics
