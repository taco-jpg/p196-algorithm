import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthTenElevenPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneFollowing
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenElevenZeroSourcePhase48Coupling

/-! Attach the canonical source-zero/image-one phase48 relation to the SAME
original D7 orbit. The accepted zero exclusion supplies the positive
phase49 following port; the current accepted OneFollowing producer then
supplies its complete phase48 trace. All original records, actual words,
and literal terminal borders remain. No additional original guard is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
open B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty
open B581Row107U9SevenAcceptedEightPhysical
open B581Row107U9SevenFourthCellPhysical
open B581U9SevenFourthNineLateContraction
open B581U9SevenFourthTenElevenLateContraction
open N76UniformCapAccounting
open PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeThreeLater
open PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing
open PhaseFortyThreeThreeSixtySources
open PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound
open PhaseFortyThreeSevenSixZeroLateRepeated
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower
open PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107U9SevenFourthTenElevenPhysical
open PhaseFortyThreeSevenEightElevenOneFollowing
open B581U9SevenElevenZeroSourcePhase48Coupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenElevenZeroSourcePhysical

abbrev U9SevenAcceptedElevenOneProducer (Q : Nat → List Nat) : Prop :=
  (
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
        ))

abbrev U9SevenElevenOneSelected (Q : Nat → List Nat) : Prop :=
  (SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
    SevenEightElevenOneFollowingTrace Q ∧
    9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
    (Q 49).tail.tail.tail.headD 0≠13 ∧
    4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13) ∧
  (SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
    SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q)

structure U9SevenElevenZeroSourceOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthTenElevenOriginalData Q B
  accepted : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenAcceptedElevenOneProducer Q
  one_following : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 49).drop 3).reverse 0=1 ∧ U9SevenElevenOneSelected Q
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.tail.headD 0=11 →
      exitCarry ((Q 47).drop 3).reverse 1=0 →
      SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q ∧
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.headD 0=11 ∧ ElevenZeroSourcePhase48Data Q

theorem closing_b581_row107_u9_seven_eleven_zero_source_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenElevenZeroSourceOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_fourth_ten_eleven_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hAccepted : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenAcceptedElevenOneProducer Q := by
    intro X hThree
    have hHeads := hOld.2.2.earlier.earlier.earlier.source_heads X hThree
    have hEightHead : (Q 49).tail.headD 0=8 :=
      (hOld.2.2.earlier.late X hThree).1
    exact returning_phase43_seven_eight_eleven_one_following
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2 hEightHead
  have hOne : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        (Q 49).tail.tail.headD 0=11 →
        exitCarry ((Q 49).drop 3).reverse 0=1 ∧
          U9SevenElevenOneSelected Q := by
    intro X hThree hEleven
    have hProducer := hAccepted X hThree
    have hEven : SevenEvenOpeningTrace Q :=
      (hOld.2.2.earlier.late X hThree).2.2.2.2.1
    obtain ⟨w,q,n47,r,y,e,u,P,A,K,D,R,h45,h46,h47,h48,h49,
      hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hRest⟩ := hEven
    obtain ⟨z,T,hRword⟩ := List.exists_cons_of_ne_nil hRne
    have hQ49 : Q 49=7::u::z::T := by
      simpa only [hRword] using h49
    have hT : bounded T := by
      intro a ha
      apply hR a
      rw [hRword]
      exact List.mem_cons_of_mem z ha
    have hTbound : exitCarry T.reverse 0≤1 :=
      exit_bound T.reverse 0 (by decide)
        (fun a ha => hT a (List.mem_reverse.mp ha))
    have hNonzero : exitCarry T.reverse 0≠0 := by
      intro hZero
      have hZeroActual : exitCarry (Q 49).tail.tail.tail.reverse 0=0 := by
        simpa only [hQ49,List.tail_cons] using hZero
      exact (hProducer.1.2 hEleven hZeroActual).2
    have hTone : exitCarry T.reverse 0=1 := by omega
    have hOneActual : exitCarry (Q 49).tail.tail.tail.reverse 0=1 := by
      simpa only [hQ49,List.tail_cons] using hTone
    have hOneCut : exitCarry ((Q 49).drop 3).reverse 0=1 := by
      rw [hQ49]
      exact hTone
    exact ⟨hOneCut,hProducer.2 hEleven hOneActual⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      accepted := hAccepted
      one_following := hOne
      late := ?_ }⟩
  intro X hThree hEleven hZero
  have hSelected : U9SevenElevenOneSelected Q := (hOne X hThree hEleven).2
  have hEven : SevenEvenOpeningTrace Q := hSelected.2.2.1
  have hEight : SevenEightOpeningFacts Q := hSelected.2.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hSelected.2.2.2.2
  exact seven_eight_eleven_zero_source_positive_image
    Q hEven hEight hPhase48 hEleven hZero

#print axioms closing_b581_row107_u9_seven_eleven_zero_source_physical
end B581Row107U9SevenElevenZeroSourcePhysical
end UniformCapLeftTailDynamics
