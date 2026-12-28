import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenSixtyLater
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenSixtyNoSeventeen

/-! Join the complete phase54 restriction to the SAME phase56/58/60 trace.
Every row uses the actual Q59 tail carry. Both entire physical parent
returns are retained. No new physical or suffix-existence premise is added. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen


open PhaseFortyThreeSevenEightElevenOneSixteen


open PhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled

open PhaseFortyThreeSevenEightElevenOneSixteenSixtyLater
open PhaseFortyThreeSevenEightElevenOneSixteenSixtyNoSeventeen

namespace PhaseFortyThreeSevenEightElevenOneSixteenSixtySharpRows

def SixteenSixtySharpHeadRows (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 59).tail.tail.reverse 1≤1 ∧
  (((Q 57).tail.headD 0=12 ∧ (Q 58).tail.headD 0=4 ∧
      (Q 59).tail.headD 0=12 ∧
      (Q 60).tail.headD 0=5+exitCarry (Q 59).tail.tail.reverse 1 ∧
      (Q 61).headD 0=15+exitCarry (Q 59).tail.tail.reverse 1) ∨
   ((Q 57).tail.headD 0=12 ∧ (Q 58).tail.headD 0=5 ∧
      (Q 59).tail.headD 0=13 ∧
      (Q 60).tail.headD 0=7+exitCarry (Q 59).tail.tail.reverse 1 ∧
      (Q 61).headD 0=17+exitCarry (Q 59).tail.tail.reverse 1) ∨
   ((Q 57).tail.headD 0=13 ∧ (Q 58).tail.headD 0=6 ∧
      (Q 59).tail.headD 0=14 ∧ exitCarry (Q 59).tail.tail.reverse 1=0 ∧
      (Q 60).tail.headD 0=9 ∧ (Q 61).headD 0=9))

private theorem sixteen_sixty_sharp_scalar (a k e t z n : Nat)
    (ha : a=12 ∨ a=13) (hk : k≤1) (ht : t≤1)
    (he : e=2*(a-10)+k) (he6 : e≤6)
    (hz : z=(e+8+1)%10+(e+8+t)%10) (hz9 : z≤9)
    (hn : n=(z+1)%10+9) :
    (a=12 ∧ e=4 ∧ e+8=12 ∧ z=5+t ∧ n=15+t) ∨
    (a=12 ∧ e=5 ∧ e+8=13 ∧ z=7+t ∧ n=17+t) ∨
    (a=13 ∧ e=6 ∧ e+8=14 ∧ t=0 ∧ z=9 ∧ n=9) := by
  have hkc : k=0 ∨ k=1 := by omega
  have htc : t=0 ∨ t=1 := by omega
  rcases ha with rfl | rfl <;>
    rcases hkc with rfl | rfl <;>
    rcases htc with rfl | rfl <;>
    simp_all

/-- The phase54 result removes the a=11 arm of the existing phase56 rows.
The remaining scalar rows use the actual K and retain every complete
phase56/58/60 terminal cut inside the original late trace. -/
theorem sixteen_sixty_sharp_sources
    (Q : Nat → List Nat) (hCoupled : SixteenSixtyCoupledTrace Q)
    (hLater : SixteenSixtyLaterTrace Q) :
    SixteenSixtyCoupledTrace Q ∧ SixteenSixtyLaterTrace Q ∧
      ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18) ∧
      SixteenSixtySharpHeadRows Q := by
  have hKeepCoupled := hCoupled
  have hKeepLater := hLater
  have hSecond := (sixteen_sixty_second_head Q hCoupled).2
  obtain ⟨B,D,A,E,K,Z,d,w,a,k,e,t,
    h55,h56,h57,h58,h59,h60,hDdef,hEdef,hZdef,
    hB,hD,hA,hE,hK,hZ,hDne,hAne,hEne,hZne,hAlen,
    hd,hwdef,ha,hkdef,he,htdef,hdset,hw,hk,ht,
    hRows56,heEq,helo,hehi,hzlo,hzhi,h13,hAr,hEr,hCr,hZr,
    hmap56,hmap58,hmap60,hcut56,hcut58,hcut60,h61head,h61range⟩ := hLater
  have hdSharp : d=9 ∨ d=18 := by
    simpa only [h56,List.tail_cons,←hd] using hSecond
  have haSharp : a=12 ∨ a=13 := by
    rcases hRows56 with h17 | h18 | h90 | h91
    · have hbad : d=17 := h17.1
      omega
    · exact Or.inl h18.2
    · exact Or.inl h90.2.2
    · exact Or.inr h91.2.2
  have hZhead :
      Z.headD 0=(e+8+1)%10+(e+8+t)%10 := by
    simp only [hZdef,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      List.headD_cons,←htdef]
  have hRows := sixteen_sixty_sharp_scalar a k e t (Z.headD 0) ((Q 61).headD 0)
    haSharp hk ht heEq hehi hZhead hzhi h61head
  refine ⟨hKeepCoupled,hKeepLater,hSecond,?_⟩
  unfold SixteenSixtySharpHeadRows
  simpa only [h57,h58,h59,h60,List.tail_cons,List.headD_cons,←ha,←he,←htdef]
    using And.intro ht hRows

/-- Keep the complete previous physical return before the sharp same-Q rows. -/
theorem returning_phase43_seven_eight_eleven_one_sixteen_sixty_sharp_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (  (  (((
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
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q ∧ ThreeSixtySourceTrace Q ∧
        SixteenSixtyCoupledTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ FiftySixSixtyTrace Q ∧
        FiftySixSixtyHeadRows Q ∧ SixteenSixtyLaterTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ SixteenSixtyLaterTrace Q ∧
        ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18) ∧
        SixteenSixtySharpHeadRows Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_sixty_later Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  have hActual := hKeep.2 h11 hone h16
  exact sixteen_sixty_sharp_sources Q hActual.1 hActual.2.2.2

/-- Keep the complete previous physical return before the sharp same-Q rows. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_sharp_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  (  (  (((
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
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q ∧ ThreeSixtySourceTrace Q ∧
        SixteenSixtyCoupledTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ FiftySixSixtyTrace Q ∧
        FiftySixSixtyHeadRows Q ∧ SixteenSixtyLaterTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ SixteenSixtyLaterTrace Q ∧
        ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18) ∧
        SixteenSixtySharpHeadRows Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_later Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  have hActual := hKeep.2 h11 hone h16
  exact sixteen_sixty_sharp_sources Q hActual.1 hActual.2.2.2

#print axioms sixteen_sixty_sharp_sources
#print axioms returning_phase43_seven_eight_eleven_one_sixteen_sixty_sharp_rows
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_sharp_rows
end PhaseFortyThreeSevenEightElevenOneSixteenSixtySharpRows
end UniformCapLeftTailDynamics
