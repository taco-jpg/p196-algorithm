import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenFollowingPhaseTwo
import P196.UniformCapLeftTailDynamics.RootEightB537ClosingFixedNineThirteen

/-! Keep all preceding original P13 records and attach the forced
closing cell1 to the physical ClosingTail. The literal deficit tail
and complete closing map are retained for the same source S.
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
open B537OriginalSecondOpeningThirteenZeroNine B537ThirteenFollowingPhaseTwo
open B537OriginalSecondOpeningThirteenFollowingPhaseTwo B537ClosingFixedNineThirteen
namespace B537OriginalSecondOpeningThirteenClosing

def SecondOpeningThirteenClosingData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W S : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    C=9::10::11::13::S →
    ∃ L,
      ClosingTail Q=8::12::7::9::8::3::11::9::10::3::11::9::1::L ∧
      Terminal16State (L++[10,13]) 10 ∧
      AlignedPaddedState L S 0 1 0 4 2 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=S

theorem closing_b537_original_second_opening_thirteen_closing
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
      SevenSevenZeroNineData Q ∧ SecondOpeningThirteenZeroNineData Q ∧
      SecondOpeningThirteenFollowingPhaseTwoData Q ∧
      SecondOpeningThirteenClosingData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing⟩ :=
    closing_b537_original_second_opening_thirteen_following_phase2
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hNew : SecondOpeningThirteenClosingData Q := by
    intro A V C T W S hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨D,J,P,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
      hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
      hP,hPImage,hPr,hPTerminal,hPMap,hR,hRImage,hRr,hRTerminal,hRMap⟩ :=
      hFixed A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
    have hCCombined : C=9::10::11::P := by rw [hCWord,hDWord]
    have hPWord : P=13::S :=
      (List.cons.inj (List.cons.inj (List.cons.inj
        (hCCombined.symm.trans hCPrefix)).2).2).2
    have hTarget : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 0 9 2=13::S :=
      hKMap.trans hPWord
    obtain ⟨L,hKWord,hLTerminal,hLState,hLMap⟩ :=
      closing_fixed_nine_thirteen_cut K S
        hK hKImage hKr hKTerminal hKImageZero hTarget
    have hPhysical : ClosingTail Q=8::12::7::9::8::3::11::9::10::3::11::9::1::L := by
      rw [hClosingWord,hTWord,hJWord,hKWord]
    exact ⟨L,hPhysical,hLTerminal,hLState,hLMap⟩
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,hNew⟩

#print axioms closing_b537_original_second_opening_thirteen_closing
end B537OriginalSecondOpeningThirteenClosing
end UniformCapLeftTailDynamics
