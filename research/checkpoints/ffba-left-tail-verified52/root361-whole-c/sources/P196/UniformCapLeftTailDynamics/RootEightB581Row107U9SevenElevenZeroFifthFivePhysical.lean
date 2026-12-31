import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenElevenZeroSourcePartitionPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyFivePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Preserve the complete original C partition and accepted producers.
The original fourth-cell correlation supplies Q41 fourth4, while the
retained Q39 word supplies third10. The accepted TenFour producer is used
only on the middle alternative. The original Q45 suffix states remain,
and the accepted SixteenPhase44 producer supplies its existing fifth5
result together with the complete retained phase44 factor.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages
open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open B581Row107U9SevenFourthCellPhysical
open B581Row107U9SevenElevenZeroSourcePartitionPhysical
open B581Row107U9SevenPhaseFortyFivePhysical
open B581U9SevenElevenZeroSourcePartition
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581Row107U9SevenElevenZeroFifthFivePhysical

abbrev U9SevenAcceptedTenFourProducer (Q : Nat → List Nat) : Prop :=
(
(
(
(
(
(
(
(
(
  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q)

structure U9SevenElevenZeroFifthFiveOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenElevenZeroSourcePartitionOriginalData Q B
  phase45 : U9SevenPhaseFortyFiveOriginalData Q B
  accepted : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenAcceptedTenFourProducer Q
  sixteen : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      (Q 39).tail.tail.headD 0=10 ∧
        (Q 41).tail.tail.tail.headD 0=4 ∧
        Terminal16State ((Q 45).drop 3++[16,16]) 10 ∧
        Terminal16State ((Q 45).drop 4++[16,16]) 3 ∧
        2≤((Q 45).drop 4).headD 0 ∧
        (Q 45).drop 4≠[] ∧
        (Q 45).tail.tail.tail.tail.headD 0=5 ∧
        ((Q 45).drop 4).headD 0=5 ∧
        ((Q 49).tail.tail.tail.headD 0=15 ∨
         (Q 49).tail.tail.tail.headD 0=16) ∧
        (MiddleTargets Q →
          MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q ∧
          (Q 43).tail.tail.tail.tail.headD 0=15 ∧
          exitCarry (Q 43).tail.tail.tail.tail.tail.reverse 0=0 ∧
          (Q 44).tail.tail.tail.tail.headD 0=11 ∧
          (Q 49).tail.tail.tail.headD 0=15)

theorem closing_b581_row107_u9_seven_eleven_zero_fifth_five_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenElevenZeroFifthFiveOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_eleven_zero_source_partition_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hFortyFive := closing_b581_row107_u9_seven_phase45_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hFourth := hOld.2.2.earlier.earlier.fourth
  have hAccepted : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenAcceptedTenFourProducer Q := by
    intro X hThree
    have hHeads := hFourth.earlier.earlier.source_heads X hThree
    have hEightHead : (Q 49).tail.headD 0=8 :=
      (hOld.2.2.earlier.earlier.earlier.late X hThree).1
    exact returning_phase43_seven_eight_eleven_one_middle_thirteen_ten_four
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2 hEightHead
  have hSixteenAccepted : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        (Q 49).tail.tail.headD 0=11 →
        exitCarry ((Q 47).drop 3).reverse 1=0 →
        (Q 49).tail.tail.tail.headD 0=16 →
        ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
          SixteenPhase44Trace Q := by
    intro X hThree hEleven hZero hSixteen
    have hPrior := hOld.2.2.earlier.earlier.remaining X hThree
    have hEarlier : SevenSevenEarlierTrace Q :=
      hPrior.1.1.1.1.1.1.1.1.1.2
    have hPartition :=
      (hOld.2.2.late X hThree hEleven hZero).2.2.2.2.2.2.2.2
    rcases hPartition with ⟨hMiddle,hActual⟩ | hRemaining
    · rcases hMiddle with h11 | h14 | h15 <;> omega
    · exact sixteen_phase44_remaining_sources Q hRemaining.2.1 hEarlier
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      phase45 := hFortyFive.2.2
      accepted := hAccepted
      sixteen := hSixteenAccepted
      late := ?_ }⟩
  intro X hThree hEleven hZero
  obtain ⟨hG,hA,hB,hRows,hPhase48,hJoin,hSameJ,hThirteen,hPartition⟩ :=
    hOld.2.2.late X hThree hEleven hZero
  have hCells := hFourth.late X hThree
  dsimp only [U9SevenFourthCellCutData] at hCells
  obtain ⟨hSigma,hC,hE,hU,hZ,hNu,hYBound,hABound,hZBound,hZTailBound,
    hYNe,hZNe,hYWord,hZWord,h42Word,h43Word,hRCell,hBCell,hBLower,hBUpper,
    hNuCell,hGCell,hZReverse,hGReverse,hYMap,hAMap,hSigmaOne,hNuZero,
    hBEight,hBForward,hAMapZero,hCellCases⟩ := hCells
  have hRFour : ((Q 41).drop 3).headD 0=4 := by
    rcases hCellCases with ⟨hc,he,hg,hz⟩ | ⟨hc,he,hg⟩ | ⟨hc,he,hg⟩
    · exact False.elim ((by decide : (11:Nat)≠9) (hG.symm.trans hg))
    · exact False.elim ((by decide : (11:Nat)≠10) (hG.symm.trans hg))
    · omega
  have h41Word :=
    (hFourth.earlier.earlier.earlier.earlier.late X hThree).2.2.2.2.2.1
  have h41Tail := congrArg
    (fun W : List Nat => W.tail.tail.tail.headD 0) h41Word
  have h41Drop := congrArg
    (fun W : List Nat => (W.drop 3).headD 0) h41Word
  simp only [List.cons_append,List.nil_append,List.tail_cons,
    List.headD_cons,List.drop] at h41Tail h41Drop
  have hFortyOneFour : (Q 41).tail.tail.tail.headD 0=4 :=
    h41Tail.trans (h41Drop.symm.trans hRFour)
  have h39Word :=
    (hFourth.earlier.earlier.earlier.earlier.earlier.late X hThree).2.2.2.2.1
  have hThirtyNineTen : (Q 39).tail.tail.headD 0=10 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0) h39Word
    simpa only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] using hh
  have h49Word : Q 49=7::8::11::((Q 49).drop 3) := hPhase48.2.2.1
  have h49Tail : (Q 49).tail.tail.tail=(Q 49).drop 3 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.tail) h49Word
    simpa only [List.tail_cons] using hh
  have hFollowing := hOld.2.2.earlier.one_following X hThree hEleven
  have hFollowingActual : exitCarry (Q 49).tail.tail.tail.reverse 0=1 :=
    (congrArg (fun W : List Nat => exitCarry W.reverse 0) h49Tail).trans hFollowing.1
  have hProducer := hAccepted X hThree
  have hMiddle : MiddleTargets Q →
      MiddleThirteenTenJoinedTrace Q ∧ MiddleThirteenTenFourFacts Q ∧
      (Q 43).tail.tail.tail.tail.headD 0=15 ∧
      exitCarry (Q 43).tail.tail.tail.tail.tail.reverse 0=0 ∧
      (Q 44).tail.tail.tail.tail.headD 0=11 ∧
      (Q 49).tail.tail.tail.headD 0=15 := by
    intro hTarget
    have hKeep := hProducer.2
      hEleven hFollowingActual hTarget hThirteen hThirtyNineTen
    have hFour := hKeep.2 hFortyOneFour
    have hFifteen := (hProducer.1.1.1.2
      hEleven hFollowingActual hTarget hThirteen).2
    exact ⟨hKeep.1,hKeep.2,hFour.1,hFour.2.1,hFour.2.2,hFifteen⟩
  let mu := exitCarry ((Q 43).drop 3).reverse 0
  let nu := exitCarry ((Q 44).drop 3).reverse 0
  let v := (18-9*mu+nu)/10
  let T := (Q 45).drop 3
  let P := (Q 45).drop 4
  obtain ⟨h45Word,h45Take,hSourceBound,hTBound,hLength,hNuBound,hVBound,
    hPadBound,h44Reverse,hPadCell,hTailMap,hWholeState,hTailState,
    hMuZero,hMuOne,hImageNe,hTNe,h45Tail,h45Reverse,h45Forward,h46Word,h47Word⟩ :=
    hFortyFive.2.2.late X hThree
  have hMu : mu=1 := (hFourth.earlier.late X hThree).2.1
  have hThirdFive : (Q 45).tail.tail.headD 0=5 :=
    (hOld.2.2.earlier.earlier.earlier.late X hThree).2.2.1
  have hThirdValue : 13-8*mu+v=5 := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.headD 0) h45Word
    have hv : (Q 45).tail.tail.headD 0=13-8*mu+v := by
      simpa only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] using hh
    exact hv.symm.trans hThirdFive
  have hVZero : v=0 := by omega
  have hNuZero45 : nu=0 := by
    have hOwn := hMuOne hMu
    omega
  have hStateBase : 19-9*mu-10*v=10 := by omega
  have hTState : Terminal16State (T++[16,16]) 10 :=
    Eq.mp (congrArg (fun b : Nat => Terminal16State (T++[16,16]) b)
      hStateBase) hTailState
  have h45Target : [8,8+mu,13-8*mu+v]++T=8::9::5::T := by
    simpa only [hVZero,hMu] using
      (rfl : ([8,8+1,13-8*1+0]++T)=(8::9::5::T))
  have h45Three : Q 45=8::9::5::T := h45Word.trans h45Target
  have hTailThree : (Q 45).tail.tail.tail=T := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.tail) h45Three
    simpa only [List.tail_cons] using hh
  have hTHead : T.headD 0=13 :=
    (congrArg (fun W : List Nat => W.headD 0) hTailThree).symm.trans hThirteen
  obtain ⟨t,V,hTWord⟩ := List.exists_cons_of_ne_nil hTNe
  have ht : t=13 := by
    simpa only [hTWord,List.headD_cons] using hTHead
  have hTWord13 : T=13::V := by
    simpa only [ht] using hTWord
  have h45Four : Q 45=8::9::5::13::V :=
    h45Three.trans (congrArg (fun W : List Nat => 8::9::5::W) hTWord13)
  have hPWord : P=V := by
    have hh := congrArg (fun W : List Nat => W.drop 4) h45Four
    simpa only [P,List.drop] using hh
  have hTCanonical : T=13::P :=
    hTWord13.trans (congrArg (fun W : List Nat => 13::W) hPWord.symm)
  have hTConsState : Terminal16State (13::(P++[16,16])) 10 := by
    simpa only [hTCanonical,List.cons_append] using hTState
  have hPState : Terminal16State (P++[16,16]) 3 :=
    terminal16_normal_step (P++[16,16]) 10 13 hTConsState (by decide) (by decide)
  have hPLower : 2≤P.headD 0 := by
    have hBounds := terminal16_head_bounds (P++[16,16]) 3 hPState
    cases hPShape : P with
    | nil =>
      simp only [hPShape,List.nil_append,List.cons_append,List.headD_cons] at hBounds
      omega
    | cons a A =>
      simp only [hPShape,List.cons_append,List.headD_cons] at hBounds
      simpa only [hPShape,List.headD_cons] using (show 2≤a by omega)
  have hPNe : P≠[] := by
    intro hNil
    have hBad : 2≤(0:Nat) := by
      simpa only [hNil,List.headD_nil] using hPLower
    omega
  have hFifthAndTarget :
      P.headD 0=5 ∧ ((Q 49).tail.tail.tail.headD 0=15 ∨
        (Q 49).tail.tail.tail.headD 0=16) := by
    rcases hPartition with ⟨hTarget,hActual⟩ | hSixteen
    · have hKeep := hMiddle hTarget
      have hSource : MiddleThirteenTenSourceTrace Q := hKeep.1.2.2.2.2.2.1
      obtain ⟨P0,D0,X0,N0,K0,A0,S0,R0,E0,k0,a0,
        h39,h40,h41,h42,h43,h44,h45,hRest⟩ := hSource
      have hFive : P.headD 0=5 := by
        have hh := congrArg (fun W : List Nat => (W.drop 4).headD 0) h45
        simpa only [P,List.drop,List.headD_cons] using hh
      exact ⟨hFive,Or.inl hKeep.2.2.2.2.2⟩
    · have hKeep := hSixteenAccepted X hThree hEleven hZero hSixteen.1
      obtain ⟨M0,B0,V0,h44,h45,hM,hB,hMWord,hFull,hFactor⟩ :=
        hKeep.2.2.2 hThirteen
      have hFive : P.headD 0=5 := by
        have hh := congrArg (fun W : List Nat => (W.drop 4).headD 0) h45
        simpa only [P,List.drop,List.headD_cons] using hh
      exact ⟨hFive,Or.inr hSixteen.1⟩
  have hTailFour : (Q 45).tail.tail.tail.tail=P := by
    have hh := congrArg (fun W : List Nat => W.tail.tail.tail.tail) h45Four
    have hV : (Q 45).tail.tail.tail.tail=V := by
      simpa only [List.tail_cons] using hh
    exact hV.trans hPWord.symm
  have hPhysicalFive : (Q 45).tail.tail.tail.tail.headD 0=5 :=
    (congrArg (fun W : List Nat => W.headD 0) hTailFour).trans hFifthAndTarget.1
  exact ⟨hThirtyNineTen,hFortyOneFour,hTState,hPState,hPLower,hPNe,
    hPhysicalFive,hFifthAndTarget.1,hFifthAndTarget.2,hMiddle⟩

end B581Row107U9SevenElevenZeroFifthFivePhysical
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenElevenZeroFifthFivePhysical.closing_b581_row107_u9_seven_eleven_zero_fifth_five_physical
