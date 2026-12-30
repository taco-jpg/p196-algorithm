import P196.UniformCapLeftTailDynamics.RootEightB537ClosingSevenElevenPhaseTwo
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningTenHeads

/-! Attach the closing7/target11 refinement to the original physical
Q1 branch, keeping ReturningLeftCap, phase29, B537, all same-word
identities and the complete phase2/phase4 residual maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroOriginalTransport
open B537PhaseTwoThreeFourFiveExclusion
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSecondOpeningCoupledSameWord
open B537OriginalRawTwentySixSevenSevenNext
open B537OriginalSecondOpeningTenHeads B537ClosingSevenElevenPhaseTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSecondOpeningTenFourFixedNine

def SecondOpeningTenFourFixedNineData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    ∃ D J P R K,
      C=9::10::D ∧ T=3::11::J ∧ D=11::P ∧ V=5::R ∧ J=9::K ∧
      bounded K ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) ∧
      exitCarry K.reverse 1=0 ∧ Terminal16State (K++[10,13]) 2 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 0 9 2=P ∧
      bounded P ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 0) ∧
      exitCarry P.reverse 0=1 ∧ Terminal16State (P++[10]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 0) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 0).reverse 0) 8=R++[16] ∧
      bounded R ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) ∧
      exitCarry R.reverse 1=1 ∧ Terminal16State R 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 1 1
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=W++[10]

theorem closing_b537_original_second_opening_ten_four_fixed_nine
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧
      SecondOpeningTenHeadsData Q ∧ SecondOpeningTenFourFixedNineData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads⟩ :=
    closing_b537_original_second_opening_ten_heads
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hNew : SecondOpeningTenFourFixedNineData Q := by
    intro A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
    obtain ⟨D,J,e,W0,hCWord,hTWord,hW0Word,he,hJ,hJImage,hJr,
      hJTerminal,hJMap,hCases⟩ :=
      hHeads A V C T hQ1 hQ3 hAWord hClosingWord hData
    have hSame : e::W0=4::W := hW0Word.symm.trans hWWord
    have hE : e=4 := (List.cons.inj hSame).1
    have hW : W0=W := (List.cons.inj hSame).2
    obtain ⟨P,R,hP,hPImage,hR,hRImage,hPr,hAlternatives⟩ := hCases
    rcases hAlternatives with
      ⟨hEight,hRest⟩ |
      ⟨hFour,hDWord,hVWord,hRr,hPTerminal,hRTerminal,hPMap,hRMap⟩
    · omega
    · have hTarget : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 0
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0) 2=
              11::P := hJMap.trans hDWord
      obtain ⟨K,hJWord,hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap⟩ :=
        closing_seven_eleven_phase2_fixed_nine J P R
          hJ hJImage hJr hJTerminal hTarget
          hP hPImage hPr hPMap hR hRr hRTerminal
      have hRMap' : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 1 1
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
              W++[10] := by
        simpa only [hW] using hRMap
      exact ⟨D,J,P,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
        hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
        hP,hPImage,hPr,hPTerminal,hPMap,
        hR,hRImage,hRr,hRTerminal,hRMap'⟩
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,hNew⟩

#print axioms closing_b537_original_second_opening_ten_four_fixed_nine
end B537OriginalSecondOpeningTenFourFixedNine
end UniformCapLeftTailDynamics
