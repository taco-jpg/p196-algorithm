import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenFive
import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenFourFollowing

/-! Attach the three exact source4 continuations to the SAME
original P13 branch. All nineteen earlier records, the source10
exclusion, and the independent closing source5 alternatives remain.
The closing map and literal terminal words are retained together.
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
open B537OriginalSecondOpeningThirteenClosing
open B537ThirteenTenReflectedZero B537ThirteenTenFiveEight
open B537OriginalSecondOpeningThirteenTen B537ThirteenTenCoupledExclusion
open B537OriginalSecondOpeningThirteenNoTen B537ClosingFiveZeroTerminal
open B537OriginalSecondOpeningThirteenFive B537ThirteenFourFollowing
namespace B537OriginalSecondOpeningThirteenFour

def SecondOpeningThirteenFourData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W P : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    C=9::10::11::13::4::P →
    ∃ L H,
      ClosingTail Q=8::12::7::9::8::3::11::9::10::3::11::9::1::L ∧
      V=5::11::8::H ∧
      bounded P ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 0) ∧
      exitCarry P.reverse 0=1 ∧ Terminal16State (P++[10]) 0 ∧
      bounded H ∧ exitCarry H.reverse 1=0 ∧ Terminal16State H 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 0 0) 1 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 0 0).reverse 0) 8=
            H++[16] ∧
      Terminal16State (L++[10,13]) 10 ∧
      AlignedPaddedState L (4::P) 0 1 0 4 2 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=4::P ∧
      ThirteenFourFollowingCases P H

theorem closing_b537_original_second_opening_thirteen_four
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
      SecondOpeningThirteenClosingData Q ∧ SecondOpeningThirteenTenData Q ∧
      SecondOpeningThirteenNoTenData Q ∧ SecondOpeningThirteenFiveData Q ∧
      SecondOpeningThirteenFourData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,hClosing,hTen,
    hNoTen,hFive⟩ :=
    closing_b537_original_second_opening_thirteen_five
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hNew : SecondOpeningThirteenFourData Q := by
    intro A V C T W P hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨a,R0,ha,hVFollow,hS,hSImage,hSr,hSTerminal,
      hR0,hR0r,hR0Terminal,hSMap,hFollowCases⟩ :=
      hFollowing A V C T W (4::P)
        hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨P0,H,hP0,hP0Image,hH,hBranches⟩ := hFollowCases
    rcases hBranches with hFirst | hSecond
    · obtain ⟨hSWord,hR0Word,hP0r,hP0Terminal,hHTerminal,hP0Map⟩ := hFirst
      have hDigit : 4=4+5*a := (List.cons.inj hSWord).1
      have haZero : a=0 := by omega
      have hSameP : P0=P := (List.cons.inj hSWord).2.symm
      subst a
      subst P0
      have hVFinal : V=5::11::8::H := by
        simpa only [Nat.add_zero,hR0Word] using hVFollow
      have hPTerminal : Terminal16State (P++[10]) 0 := by
        simpa only [Nat.mul_zero] using hP0Terminal
      have hHTerminalOne : Terminal16State H 1 := by
        simpa only [Nat.sub_zero] using hHTerminal
      have hPMap : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned P 0 0) 1 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned P 0 0).reverse 0) 8=
              H++[16] := by
        simpa only [Nat.sub_zero] using hP0Map
      obtain ⟨L,hPhysical,hLTerminal,hLStart,hLMap⟩ :=
        hClosing A V C T W (4::P)
          hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
      have hCases := thirteen_four_following_cases P H
        hP0 hP0Image hP0r hPTerminal hH hHTerminalOne hPMap
      exact ⟨L,H,hPhysical,hVFinal,hP0,hP0Image,hP0r,hPTerminal,
        hH,hCases.1,hHTerminalOne,hPMap,hLTerminal,hLStart,hLMap,hCases⟩
    · have hDigit : 4=5+5*a := (List.cons.inj hSecond.1).1
      omega
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,hClosing,hTen,
    hNoTen,hFive,hNew⟩

#print axioms closing_b537_original_second_opening_thirteen_four
end B537OriginalSecondOpeningThirteenFour
end UniformCapLeftTailDynamics
