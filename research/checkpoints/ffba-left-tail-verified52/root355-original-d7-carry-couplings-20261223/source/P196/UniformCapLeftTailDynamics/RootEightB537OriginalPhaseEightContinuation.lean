import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondThreeThreeMaps
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalEightSixLateExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightThreeFourteenSevenContinuation

/-! Attach the complete phase8 physical next9/14 residual to the SAME
original phase7/phase10 words. The original eight-six exclusion forces
the second3 case, so the public closing endpoint adds no prefix guard.
All original three-map data, physical [4] border, terminal [10] border
and actual phase10 target suffix remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates CarryAnnotatedPrefixInverse
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroResidualSources B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
open B537Q11ZeroHeadScalar B537Q11ZeroOriginalTransport
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs B537ThirdResidualEightNineHeadFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseNineElevenSameWordPredecessor PhaseSevenNineSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537RawTwentySixFirstPhaseSevenExclusion B537PhaseSixThirteenTwelveSixteen
open B537OriginalRawTwentySixThirdTwoPairs B537OriginalRawTwentySixEightSixSeventeen
open B537OriginalRawTwentySixSevenSevenNext B537OriginalP13Exclusion

open B537PhaseSixEightNineThreeSeven B537RawTwentySixThirdPhaseSevenSameWord
open B537OriginalRawTwentySixRemainingCases B537PhaseFourEightTenFive

open B537OriginalSecondThreeEightTenFive B537SecondThreePhaseSixEight
open B537Q9RawTwentySixSeven B537Q9RawTwentySixSevenPairs
open B537OriginalSecondThreeThreeMaps B537OriginalEightSixLateExclusion
open B537PhaseEightThreeFourteenSevenContinuation
namespace B537OriginalPhaseEightContinuation

theorem second_three_phase8_physical_continuation
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat)
    (hEarlier : SecondThreeEarlierData Q B n R29)
    (hSecond : (Q 7).take 7=[8,13,12,16,8,9,3]) :
    ∃ C, (Q 9).drop 6=14::7::C ∧ bounded C ∧
      PhaseEightThreeFourteenSevenPhysicalResidual
        ((Q 7).drop 7) (C++[16]) := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ := hEarlier
  obtain ⟨K,hQ9Word,hK,hKImage,hKr,hKTerminal,hMap10⟩ := hSeventeen
  have hPairs := phase10_raw_twenty_six_seven_pairs
    K ((Q 11).drop 9++[10])
    (phase10_raw_twenty_six_seven
      K ((Q 11).drop 9++[10]) hK hKImage hKr hKTerminal hMap10)
  have hDrop9 : (Q 9).drop 6=K := by
    have hh := congrArg (fun A : List Nat => A.drop 6) hQ9Word
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  obtain ⟨U,V,hV,hQ7,hVResidual,hQ7Cases⟩ := hPhaseSeven
  have hSecondU : (8::U).take 7=[8,13,12,16,8,9,3] := by
    simpa only [hQ7] using hSecond
  obtain ⟨T,hT,hBranches⟩ := hVResidual
  rcases hBranches with ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 3 9 13
      hV hWord (by decide)
    have hBad := hSecondU.symm.trans hOther
    have hDigit : (8 : Nat)=3 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun A : List Nat => (A.drop 4).headD 0) hBad
    omega
  · have hQ7Word : Q 7=8::13::12::16::8::9::3::(Q 7).drop 7 := by
      simpa only [hSecond,List.cons_append,List.nil_append] using
        (List.take_append_drop 7 (Q 7)).symm
    have hUWord : U=13::12::16::8::9::3::(Q 7).drop 7 :=
      (List.cons.inj (hQ7.symm.trans hQ7Word)).2
    have hVCanonical :
        V=13::12::16::8::9::3::((Q 7).drop 7++[4]) := by
      simpa only [hUWord,List.cons_append] using hV
    have hTCanonical : T=(Q 7).drop 7++[4] := by
      have hh := congrArg (fun A : List Nat => A.drop 6)
        (hWord.symm.trans hVCanonical)
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    have hMapK : paddedScan (aligned T 0 0) 0 0
        (6+exitCarry (aligned T 0 0).reverse 0) 8=K++[16] := by
      simpa only [hDrop9] using hMap8
    obtain ⟨A,hA,hPairCases⟩ := hPairs
    rcases hPairCases with ⟨hKWord,hAImage,hAr,hMarked,hCut⟩ |
      ⟨hKWord,hAImage,hAr,hMarked,hCut⟩
    · have hTarget : K++[16]=9::13::(A++[16]) := by
        simpa only [List.cons_append] using
          congrArg (fun S : List Nat => S++[16]) hKWord
      exact False.elim (phase8_three_nine_thirteen_impossible T (A++[16])
        hT hTImage hTr hTTerminal (hMapK.trans hTarget))
    · have hTarget : K++[16]=14::7::(A++[16]) := by
        simpa only [List.cons_append] using
          congrArg (fun S : List Nat => S++[16]) hKWord
      have hPhysical := phase8_three_fourteen_seven_physical_complete_cut
        ((Q 7).drop 7) (A++[16])
        (by simpa only [hTCanonical] using hT)
        (by simpa only [hTCanonical] using hTImage)
        (by simpa only [hTCanonical] using hTr)
        (by simpa only [hTCanonical] using hTTerminal)
        (by simpa only [hTCanonical] using (hMapK.trans hTarget))
      exact ⟨A,hDrop9.trans hKWord,hA,hPhysical⟩
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 8 9 7
      hV hWord (by decide)
    have hBad := hSecondU.symm.trans hOther
    have hDigit : (3 : Nat)=7 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun A : List Nat => (A.drop 6).headD 0) hBad
    omega

structure OriginalPhaseEightContinuationData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  earlier : SecondThreeThreeMapsOriginalData Q B n R29
  second : (Q 7).take 7=[8,13,12,16,8,9,3]
  phase8 : ∃ C, (Q 9).drop 6=14::7::C ∧ bounded C ∧
    PhaseEightThreeFourteenSevenPhysicalResidual
      ((Q 7).drop 7) (C++[16])

theorem closing_b537_original_phase8_physical_continuation
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    OriginalPhaseEightContinuationData Q B n R29 := by
  have hEarlier := closing_b537_original_second_three_three_maps
    Q h B n R29 hWhole h29 hB9 hPrefix
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hSecond⟩ :=
    closing_b537_raw_twenty_six_phase7_second
      Q h B n R29 hWhole h29 hB9 hPrefix
  exact ⟨hEarlier,hSecond,second_three_phase8_physical_continuation
    Q B n R29 hEarlier.earlier.earlier.earlier hSecond⟩

#print axioms second_three_phase8_physical_continuation
#print axioms closing_b537_original_phase8_physical_continuation
end B537OriginalPhaseEightContinuation
end UniformCapLeftTailDynamics
