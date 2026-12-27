import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenZeroLower
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateEleven

/-! The r11/c0 branch is excluded by two bounds on the identical actual
Q53 fourth cell. Both complete earlier and later producers are retained.
This source contains only theorem applications and typed projections;
its own and pending supplier native status remains uncompiled. -/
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
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenSixZeroLateEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenZeroExclusion

abbrev SevenEightElevenZeroJointTrace (Q : Nat → List Nat) : Prop :=
  (SevenEightElevenZeroFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
    SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q ∧
    (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0) ∧
  ((ThreeSixtySourceTrace Q ∧ FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
    ElevenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    exitCarry (Q 53).tail.tail.tail.reverse 1=0 ∧
    (Q 53).tail.tail.tail.headD 0≤7)

/-- The two bounds refer to the same Q53 suffix, identified by the
retained whole word Q53=9::5::11::V. No branch-specific late adapter is used. -/
theorem seven_eight_eleven_zero_impossible
    (Q : Nat → List Nat)
    (hEarlier : SevenEightElevenZeroFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q ∧
      (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hRows : FiftySixSixtyHeadRows Q) :
    SevenEightElevenZeroJointTrace Q ∧ False := by
  have hHeads : (Q 53).tail.headD 0=5 ∧ (Q 53).tail.tail.headD 0=11 := by
    obtain ⟨t,b,T,E,B,D,A,G,V,h49,h50,h51,h52,h53,_⟩ := hEarlier.1
    exact ⟨by simp only [h53,List.tail_cons,List.headD_cons],
      by simp only [h53,List.tail_cons,List.headD_cons]⟩
  have hLate := three_sixty_head_eleven_sources Q hSixty hUniform hRows hHeads.1 hHeads.2
  have hImpossible : False := (by decide : ¬(9:Nat)≤7)
    (Nat.le_trans hEarlier.2.2.2.2.2 hLate.2.2.2.2)
  exact ⟨⟨hEarlier,hLate⟩,hImpossible⟩

theorem returning_phase43_seven_eight_eleven_zero_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
        SevenEightElevenZeroJointTrace Q ∧ False) := by
  have hKeep := returning_phase43_seven_eight_eleven_zero_lower Q h hsix hp hk7 h8
  have hLeadingParent := hKeep.1.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  have hRefined : SevenSevenSixtyRefined Q := hOpeningParent.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hUniformParents := hOpeningParent.1.1.2
  have hUniform : FiftySixSixtyTrace Q := hUniformParents.2.1
  have hRows : FiftySixSixtyHeadRows Q := hUniformParents.2.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  have hInner : SevenEightElevenZeroFollowingTrace Q := (hKeep.1.2 h11 hzero).1
  have hEarlier : SevenEightElevenZeroFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q ∧
      (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0 :=
    ⟨hInner,hEven,hEight,hKeep.2 h11 hzero⟩
  exact seven_eight_eleven_zero_impossible Q hEarlier hSixty hUniform hRows

theorem returning_phase12_two_second9_seven_eight_eleven_zero_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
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
        SevenEightElevenZeroJointTrace Q ∧ False) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_zero_lower Q h P hrow12 h9 hk7 h8
  have hLeadingParent := hKeep.1.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  have hRefined : SevenSevenSixtyRefined Q := hOpeningParent.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hUniformParents := hOpeningParent.1.1.2
  have hUniform : FiftySixSixtyTrace Q := hUniformParents.2.1
  have hRows : FiftySixSixtyHeadRows Q := hUniformParents.2.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  have hInner : SevenEightElevenZeroFollowingTrace Q := (hKeep.1.2 h11 hzero).1
  have hEarlier : SevenEightElevenZeroFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q ∧
      (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0 :=
    ⟨hInner,hEven,hEight,hKeep.2 h11 hzero⟩
  exact seven_eight_eleven_zero_impossible Q hEarlier hSixty hUniform hRows

end PhaseFortyThreeSevenEightElevenZeroExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroExclusion.seven_eight_eleven_zero_impossible

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroExclusion.returning_phase43_seven_eight_eleven_zero_exclusion

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroExclusion.returning_phase12_two_second9_seven_eight_eleven_zero_exclusion
