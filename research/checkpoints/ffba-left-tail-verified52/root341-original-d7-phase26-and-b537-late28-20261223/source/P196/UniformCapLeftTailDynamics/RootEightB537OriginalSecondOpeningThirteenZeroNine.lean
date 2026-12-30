import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningTenFourNoFourteen
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenSevenZeroNine
import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenZeroNineHeads

/-! The original P13/zero-Q9-port continuation retains both exact
phase2/phase4/phase6/phase8 head correlations. All earlier original
records and the coupled Q9/Q11/Q13 zero-nine maps are returned.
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
open B537Q11ZeroOriginalTransport B537RawTwentySixThirdCorrelatedPairs
open B537PhaseTwoThreeFourFiveExclusion
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSecondOpeningCoupledSameWord
open B537OriginalRawTwentySixSevenSevenNext B537OriginalSecondOpeningTenHeads
open B537OriginalSecondOpeningTenFourFixedNine B537OriginalSevenSevenFourTail
open B537OriginalSecondOpeningTenFourNoFourteen
open B537OriginalSevenSevenZeroNine B537ThirteenZeroNineHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSecondOpeningThirteenZeroNine

def SecondOpeningThirteenZeroNineData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W S : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    C=9::10::11::13::S →
    ∃ R Y, V=5::R ∧ Y=(Q 7).drop 12++[4] ∧
      ThirteenZeroNineHeadCases S R W Y

theorem closing_b537_original_second_opening_thirteen_zero_nine
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7])
    (hPort : exitCarry ((Q 9).drop 11).reverse 1=0) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧ SecondOpeningTenHeadsData Q ∧
      SecondOpeningTenFourFixedNineData Q ∧ ThirdTenthPairData Q ∧
      SevenSevenFourTailData Q ∧ SecondOpeningTenFourNoFourteenData Q ∧
      SevenSevenZeroNineData Q ∧ SecondOpeningThirteenZeroNineData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen⟩ :=
    closing_b537_original_second_opening_ten_four_no_fourteen
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  obtain ⟨hWhole2,hPhase242,hCoverage2,hZero2,hPairs2,hNext2,hZeroNine⟩ :=
    closing_b537_original_seven_seven_zero_nine
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hNew : SecondOpeningThirteenZeroNineData Q := by
    intro A V C T W S hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨D,J,P,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
      hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
      hP,hPImage,hPr,hPTerminal,hPMap,hR,hRImage,hRr,hRTerminal,hRMap⟩ :=
      hFixed A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
    obtain ⟨Y,hYPhysical,hW,hWImage,hWr,hWTerminal,hWMap,
      hY,hYImage,hYr,hYTerminal,hYMap⟩ := hFourTail W hWWord
    obtain ⟨U,Z,E,hQ9Word,hZeroNineRest⟩ := hZeroNine
    have hCCombined : C=9::10::11::P := by rw [hCWord,hDWord]
    have hPWord : P=13::S :=
      (List.cons.inj (List.cons.inj (List.cons.inj
        (hCCombined.symm.trans hCPrefix)).2).2).2
    have hS : bounded S := fun z hz => hP z
      (by rw [hPWord]; exact List.mem_cons_of_mem 13 hz)
    have hSourceImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0) := by
      simpa only [hPWord] using hPImage
    have hSourceMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (13::S) 1 0).reverse 0) 8=
            R++[16] := by
      simpa only [hPWord] using hPMap
    have hTargetMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0) 0 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0).reverse 0) 8=
            9::(U++[16]) := by
      simpa only [hQ9Word,List.cons_append] using hYMap
    exact ⟨R,Y,hVWord,hYPhysical,
      phase2_thirteen_phase4_six_eight_zero_nine_heads S R W Y U
        hS hSourceImage hSourceMap hR hRImage hRMap
        hW hWImage hWr hWMap hY hYImage hYr hTargetMap⟩
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hNew⟩

#print axioms closing_b537_original_second_opening_thirteen_zero_nine
end B537OriginalSecondOpeningThirteenZeroNine
end UniformCapLeftTailDynamics
