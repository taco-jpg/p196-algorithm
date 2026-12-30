import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondThreeEightTenFiveExclusion

/-! Expose the original second3 phase6 target head without the former
Q5 eight-ten-five guard. Reuse the existing phase7 source and phase10
pair suppliers; no finite inverse or accepted proof is replayed.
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
namespace B537SecondThreePhaseSixTargetEight

theorem second_three_phase6_target_eight
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat)
    (hEarlier : SecondThreeEarlierData Q B n R29)
    (hSecond : (Q 7).take 7=[8,13,12,16,8,9,3]) :
    ∃ Z, (Q 7).drop 7=8::Z ∧ (Q 7).drop 8=Z ∧
      Q 7=8::13::12::16::8::9::3::8::Z := by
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
      obtain ⟨Z,hTWord⟩ := phase8_three_fourteen_seven_source_eight
        T (A++[16]) hT hTImage hTr hTTerminal (hMapK.trans hTarget)
      have hAppend : (Q 7).drop 7++[4]=8::Z :=
        hTCanonical.symm.trans hTWord
      have hTail : ∃ D, (Q 7).drop 7=8::D := by
        cases hW : (Q 7).drop 7 with
        | nil =>
          have hBad : (4 : Nat)=8 := by
            simpa only [hW,List.nil_append,List.headD_cons] using
              congrArg (fun W : List Nat => W.headD 0) hAppend
          omega
        | cons a D =>
          have ha : a=8 := by
            simpa only [hW,List.cons_append,List.headD_cons] using
              congrArg (fun W : List Nat => W.headD 0) hAppend
          exact ⟨D,by simpa only [ha] using hW⟩
      obtain ⟨D,hD⟩ := hTail
      have hFull : Q 7=8::13::12::16::8::9::3::8::D := by
        simpa only [hD] using hQ7Word
      have hCanonical : (Q 7).drop 8=D := by
        simpa only [List.drop_succ_cons,List.drop_zero] using
          congrArg (fun W : List Nat => W.drop 8) hFull
      exact ⟨D,hD,hCanonical,hFull⟩
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 8 9 7
      hV hWord (by decide)
    have hBad := hSecondU.symm.trans hOther
    have hDigit : (3 : Nat)=7 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun A : List Nat => (A.drop 6).headD 0) hBad
    omega

#print axioms second_three_phase6_target_eight
end B537SecondThreePhaseSixTargetEight
end UniformCapLeftTailDynamics
