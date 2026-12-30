import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningTenFourFixedNine
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenSevenFourTail
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoFourteenZeroPhaseFourExclusion

/-! Remove the next physical Q1 coefficient14 inside the original
second-closing, Q3-next10, Q5-next4 branch. The phase6 zero port is
on the SAME W used by the retained complete phase4 map.
All prior original-scope data and full phase6/phase8 maps remain.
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
open B537PhaseTwoFourteenZeroPhaseFourExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSecondOpeningTenFourNoFourteen

def SecondOpeningTenFourNoFourteenData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    ∀ S : List Nat, C=9::10::11::14::S → False

theorem closing_b537_original_second_opening_ten_four_no_fourteen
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
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧ SecondOpeningTenHeadsData Q ∧
      SecondOpeningTenFourFixedNineData Q ∧ ThirdTenthPairData Q ∧
      SevenSevenFourTailData Q ∧ SecondOpeningTenFourNoFourteenData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,hFixed⟩ :=
    closing_b537_original_second_opening_ten_four_fixed_nine
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  obtain ⟨hWhole2,hPhase242,hCoverage2,hZero2,hPairs,hNext2,hFourTail⟩ :=
    closing_b537_original_seven_seven_four_tail
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hNew : SecondOpeningTenFourNoFourteenData Q := by
    intro A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord S hCPrefix
    obtain ⟨D,J,P,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
      hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
      hP,hPImage,hPr,hPTerminal,hPMap,hR,hRImage,hRr,hRTerminal,hRMap⟩ :=
      hFixed A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
    obtain ⟨Y,hYPhysical,hW,hWImage,hWr,hWTerminal,hWMap,
      hY,hYImage,hYr,hYTerminal,hYMap⟩ := hFourTail W hWWord
    have hCCombined : C=9::10::11::P := by rw [hCWord,hDWord]
    have hPWord : P=14::S :=
      (List.cons.inj (List.cons.inj (List.cons.inj
        (hCCombined.symm.trans hCPrefix)).2).2).2
    have hS : bounded S := fun z hz => hP z
      (by rw [hPWord]; exact List.mem_cons_of_mem 14 hz)
    have hSourceImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0) := by
      simpa only [hPWord] using hPImage
    have hSourceTerminal : Terminal16State ((14::S)++[10]) 9 := by
      simpa only [hPWord] using hPTerminal
    have hSourceMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0).reverse 0) 8=
            R++[16] := by
      simpa only [hPWord] using hPMap
    exact phase2_fourteen_phase4_zero_target_impossible S R W
      hS hSourceImage hSourceTerminal hSourceMap
      hR hRImage hRr hRTerminal hRMap hWr
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNew⟩

#print axioms closing_b537_original_second_opening_ten_four_no_fourteen
end B537OriginalSecondOpeningTenFourNoFourteen
end UniformCapLeftTailDynamics
