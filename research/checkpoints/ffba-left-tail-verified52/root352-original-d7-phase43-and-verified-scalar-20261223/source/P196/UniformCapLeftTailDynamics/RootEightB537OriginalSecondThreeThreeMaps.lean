import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondThreePhaseTwoNine
import P196.UniformCapLeftTailDynamics.RootEightB537SecondThreePhaseSixTargetEight
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoTerminalTwoFourEightCut
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoFourEightFollowingCuts
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoFourSixZeroEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoFourSixTwoEightExclusion

/-! Retain the original second3 record and couple the SAME phase2,
phase4 and phase6 suffix maps. The middle16,11 family is excluded
for both original target4/8 choices. All canonical cuts and borders
remain; the other two complete source families are retained.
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

open B537OriginalSecondThreeEightTenFive
open B537OriginalSecondThreeEightTenFiveExclusion
open B537PhaseFourEightFourteenFifteen
open B537OriginalSecondThreeRemaining B537PhaseTwoEightEightExclusion
open B537PhaseTwoStateNineEightEightCut
open B537OriginalSecondThreePhaseTwoNine B537SecondThreePhaseSixTargetEight
open B537PhaseTwoTerminalTwoFourEightCut B537PhaseTwoFourEightFollowingCuts
open B537PhaseTwoFourSixZeroEightExclusion
open B537PhaseTwoFourSixTwoEightExclusion
namespace B537OriginalSecondThreeThreeMaps

def PhaseFourRemainingPair (C L : List Nat) (d : Nat) : Prop :=
  (d=4 ∧ exitCarry C.reverse 1=0 ∧ Terminal16State C 1 ∧
    AlignedPaddedState C (L++[10]) 0 1 1 8 4 0 ∧
    paddedScan (aligned C 0 1) 0 1
      (8+exitCarry (aligned C 0 1).reverse 1) 4=L++[10]) ∨
  (d=8 ∧ exitCarry C.reverse 1=1 ∧ Terminal16State C 5 ∧
    AlignedPaddedState C (L++[10]) 0 1 1 8 4 1 ∧
    paddedScan (aligned C 0 1) 1 1
      (7+exitCarry (aligned C 0 1).reverse 1) 4=L++[10])

def PhaseTwoRemainingPair (S C : List Nat) (d : Nat) : Prop :=
  (d=4 ∧ ∃ E, S=12::5::10::E ∧ bounded E ∧
    bounded (aligned E 1 0) ∧ exitCarry E.reverse 0=1 ∧
    Terminal16State (E++[10]) 8 ∧
    AlignedPaddedState E (C++[16]) 1 0 0 1 8 1 ∧
    paddedScan (aligned E 1 0) 0 0
      (1+exitCarry (aligned E 1 0).reverse 0) 8=C++[16]) ∨
  (∃ X, S=16::15::X ∧ bounded X ∧ bounded (aligned X 1 0) ∧
    exitCarry X.reverse 0=1 ∧ Terminal16State (X++[10]) 8 ∧
    paddedScan (aligned X 1 0) 1 0
      (2+exitCarry (aligned X 1 0).reverse 0) 8=d::(C++[16]) ∧
    PhaseTwoStateEightFollowingCases X (C++[16]) d)

structure SecondThreeThreeMapsOriginalData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  earlier : SecondThreePhaseTwoNineOriginalData Q B n R29
  late : (Q 7).take 7=[8,13,12,16,8,9,3] →
    ∃ d C L Z S, (d=4 ∨ d=8) ∧
      Q 3=10::12::8::5::8::8::d::C ∧ (Q 3).drop 7=C ∧
      Q 5=3::7::13::9::8::14::15::L ∧ (Q 5).drop 7=L ∧
      Q 7=8::13::12::16::8::9::3::8::Z ∧ (Q 7).drop 8=Z ∧
      Q 1=12::12::10::15::S ∧ (Q 1).drop 4=S ∧
      bounded S ∧ bounded (aligned S 1 0) ∧
      exitCarry S 1=0 ∧ exitCarry S.reverse 0=1 ∧
      Terminal16State (S++[10]) 9 ∧
      paddedScan (aligned S 1 0) 1 0
        (2+exitCarry (aligned S 1 0).reverse 0) 8=
          8::8::d::(C++[16]) ∧
      bounded C ∧ bounded (aligned C 0 1) ∧
      bounded L ∧ bounded (aligned L 1 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 8 ∧
      paddedScan (aligned L 1 1) 1 0
        (2+exitCarry (aligned L 1 1).reverse 0) 2=8::(Z++[4]) ∧
      PhaseFourRemainingPair C L d ∧ PhaseTwoRemainingPair S C d

theorem closing_b537_original_second_three_three_maps
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    SecondThreeThreeMapsOriginalData Q B n R29 := by
  have hData := closing_b537_original_second_three_phase2_nine
    Q h B n R29 hWhole h29 hB9 hPrefix
  refine { earlier := hData, late := ?_ }
  intro hSecond
  obtain ⟨S,hQ1Word,hSCanonical,hS,hSImage,hSForward,hSReverse,hSState,
      hOldTarget,hOldR,hMap2,hSourceCut⟩ := hData.late hSecond
  obtain ⟨L,hQ5Word,hLCanonical,hL,hLImage,hLReverse,hLState,hMap6,
      hCut4,hQ3Choices⟩ := hData.earlier.late hSecond
  obtain ⟨Z,hQ7Tail,hZCanonical,hQ7Word⟩ :=
    second_three_phase6_target_eight Q B n R29 hData.earlier.earlier hSecond
  have hMap6Actual : paddedScan (aligned L 1 1) 1 0
      (2+exitCarry (aligned L 1 1).reverse 0) 2=8::(Z++[4]) := by
    simpa only [hQ7Tail,List.cons_append] using hMap6
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ := hData.earlier.earlier
  obtain ⟨T,hQ3Word0,hT,hTImage,hTReverse,hTState,hOldMap4⟩ := hFour
  have hDrop3 : (Q 3).drop 4=T := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      congrArg (fun W : List Nat => W.drop 4) hQ3Word0
  have hQ3Base : Q 3=10::12::8::5::(Q 3).drop 4 := by
    simpa only [hDrop3] using hQ3Word0
  obtain ⟨C,hC,hCImage,hFourChoices⟩ := hCut4
  have hCommon : ∃ d, (d=4 ∨ d=8) ∧
      Q 3=10::12::8::5::8::8::d::C ∧ (Q 3).drop 7=C ∧
      PhaseFourRemainingPair C L d := by
    rcases hFourChoices with
      ⟨hWord,hCReverse,hCState,hCFrame,hCMap⟩ |
      ⟨hWord,hCReverse,hCState,hCFrame,hCMap⟩
    · have hFull : Q 3=10::12::8::5::8::8::4::C := by
        simpa only [hWord] using hQ3Base
      have hCanonical : (Q 3).drop 7=C := by
        simpa only [List.drop_succ_cons,List.drop_zero] using
          congrArg (fun W : List Nat => W.drop 7) hFull
      exact ⟨4,Or.inl rfl,hFull,hCanonical,
        Or.inl ⟨rfl,hCReverse,hCState,hCFrame,hCMap⟩⟩
    · have hFull : Q 3=10::12::8::5::8::8::8::C := by
        simpa only [hWord] using hQ3Base
      have hCanonical : (Q 3).drop 7=C := by
        simpa only [List.drop_succ_cons,List.drop_zero] using
          congrArg (fun W : List Nat => W.drop 7) hFull
      exact ⟨8,Or.inr rfl,hFull,hCanonical,
        Or.inr ⟨rfl,hCReverse,hCState,hCFrame,hCMap⟩⟩
  obtain ⟨d,hd,hQ3Word,hCCanonical,hPhase4⟩ := hCommon
  have hDrop6 : (Q 3).drop 6=d::C := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      congrArg (fun W : List Nat => W.drop 6) hQ3Word
  have hTarget : (Q 3).drop 6++[16]=d::(C++[16]) := by
    simp only [hDrop6,List.cons_append]
  have hR : C++[16]≠[] := by simp
  have hFullMap2 : paddedScan (aligned S 1 0) 1 0
      (2+exitCarry (aligned S 1 0).reverse 0) 8=
        8::8::d::(C++[16]) := by
    simpa only [hTarget] using hMap2
  have hCut2 : PhaseTwoStateNineEightEightResidual S (d::(C++[16])) := by
    simpa only [hTarget] using hSourceCut
  have hRestricted : PhaseTwoRemainingPair S C d := by
    obtain ⟨X,hX,hCases⟩ := hCut2
    rcases hCases with
      ⟨hSWord,hXImage,hXReverse,hXState,hXFrame,hXMap⟩ |
      ⟨hSWord,hXImage,hXReverse,hXState,hXFrame,hXMap⟩ |
      ⟨hSWord,hXImage,hXReverse,hXState,hXFrame,hXMap⟩
    · obtain ⟨hd4,E,hXWord,hE,hEImage,hEReverse,hEState,hEFrame,hEMap⟩ :=
        phase2_terminal_two_target_four_eight_cut
          X (C++[16]) d hd hR hX hXImage hXReverse hXState hXMap
      have hCombined : S=12::5::10::E := by
        simpa only [hXWord] using hSWord
      exact Or.inl ⟨hd4,E,hCombined,hE,hEImage,hEReverse,hEState,hEFrame,hEMap⟩
    · obtain ⟨E,hE,hEImage,hEReverse,hFollowing⟩ :=
        phase2_state_four_following_four_eight_complete_cut
          X (C++[16]) d hd hR hX hXImage hXReverse hXState hXMap
      rcases hFollowing with
        ⟨hd4,hXWord,hEState,hEFrame,hEMap⟩ |
        ⟨hd8,hXWord,hEState,hEFrame,hEMap⟩
      · rcases hPhase4 with
          ⟨hd4Again,hCReverse,hCState,hCFrame,hCMap⟩ |
          ⟨hd8Again,hCReverse,hCState,hCFrame,hCMap⟩
        · exact False.elim
            (phase2_zero_phase4_base_eight_phase6_target_eight_impossible
              E C L Z hE hEImage hEReverse hEState hEMap
              hC hCImage hCReverse hCMap hL hLImage hLReverse hMap6Actual)
        · omega
      · rcases hPhase4 with
          ⟨hd4Again,hCReverse,hCState,hCFrame,hCMap⟩ |
          ⟨hd8Again,hCReverse,hCState,hCFrame,hCMap⟩
        · omega
        · exact False.elim
            (phase2_two_phase4_base_seven_phase6_target_eight_impossible
              E C L Z hE hEImage hEReverse hEState hEMap
              hC hCImage hCReverse hCState hCMap hL hLImage hLReverse hMap6Actual)
    · have hFollowing := phase2_state_eight_following_four_eight_complete_cut
        X (C++[16]) d hd hR hX hXImage hXReverse hXState hXMap
      exact Or.inr ⟨X,hSWord,hX,hXImage,hXReverse,hXState,hXMap,hFollowing⟩
  exact ⟨d,C,L,Z,S,hd,hQ3Word,hCCanonical,hQ5Word,hLCanonical,
    hQ7Word,hZCanonical,hQ1Word,hSCanonical,hS,hSImage,hSForward,
    hSReverse,hSState,hFullMap2,hC,hCImage,hL,hLImage,hLReverse,hLState,
    hMap6Actual,hPhase4,hRestricted⟩

#print axioms closing_b537_original_second_three_three_maps
end B537OriginalSecondThreeThreeMaps
end UniformCapLeftTailDynamics
