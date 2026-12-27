import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenEleven
import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts

/-! A complete same-word residual carry obstruction for the actual
middle o10/t11 arm. The pad-four lift applies the accepted shifted-prefix
theorem after prepending fourteen. No new carry induction is used.
Both entire previous physical producers remain literal first conjuncts.
This source has not been compiled or kernel checked. -/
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
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open ShiftedZeroPrefix

private theorem fourteen_pad_remainder
    (c : Nat) (hc : c≤1) : (14+c)%10=4+c := by
  omega

/-- A pad-four variant of the accepted one-inlet lift. The same actual
reverse carry remains in the pad, and the target inlet remains one. -/
theorem one_inlet_four_pad_source_one_target_zero
    (P : List Nat) (hP : bounded P) (hone : exitCarry P 1=1)
    (hB : bounded (wordOne P (4+exitCarry P.reverse 0))) :
    exitCarry (wordOne P (4+exitCarry P.reverse 0)) 1=0 := by
  let c := exitCarry P.reverse 0
  have hrev : bounded P.reverse := by
    intro x hx
    exact hP x (List.mem_reverse.mp hx)
  have hc : c≤1 := exit_bound P.reverse 0 (by decide) hrev
  have hm : (14+c)%10=4+c := fourteen_pad_remainder c hc
  have hd : digits (14::P).reverse 0=digits P.reverse 0++[4+c] := by
    rw [List.reverse_cons,digits_append]
    change digits P.reverse 0++[(14+c)%10]=digits P.reverse 0++[4+c]
    rw [hm]
  have hh : (digits (14::P).reverse 0).reverse=
      (4+c)::(digits P.reverse 0).reverse := by
    rw [hd]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  have hw : word (14::P) 6=10::wordOne P (4+c) := by
    unfold word wordOne
    rw [hh]
    rfl
  have hsource : exitCarry (14::P) 0=1 := by
    change exitCarry P 1=1
    exact hone
  have hsourceB : bounded (14::P) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hP x hx
  have htargetB : bounded (word (14::P) 6) := by
    intro x hx
    rw [hw] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hB x hx
  have hout := ShiftedZeroPrefix.source_one_target_zero (14::P) 6
    hsourceB hsource htargetB
  rw [hw] at hout
  change exitCarry (wordOne P (4+c)) 1=0 at hout
  exact hout

/-- The entire residual after the leading eleven, including its
terminal pad and the distinct source/reverse inlets zero and one. -/
def middleZeroPhase46Tail (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C 0++[4+exitCarry C 0])
    (0::(digits C.reverse 1).reverse)

theorem one_phase46_nine_complete_factor
    (C : List Nat) (hCr : exitCarry C.reverse 1=1) :
    onePhase46Tail (9::C)=11::middleZeroPhase46Tail C := by
  have hr : exitCarry (9::C).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold onePhase46Tail middleZeroPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 9 C 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hCr,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- Reversing the complete residual identifies the accepted shifted
word on the same reversed source; no terminal cell is discarded. -/
theorem reverse_middle_zero_phase46_tail (C : List Nat) :
    (middleZeroPhase46Tail C).reverse=
      wordOne C.reverse (4+exitCarry C 0) := by
  have hlen : (digits C 0++[4+exitCarry C 0]).length=
      (0::(digits C.reverse 1).reverse).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      digits_length,List.length_reverse]
  unfold middleZeroPhase46Tail wordOne
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

/-- The source and target bounds refer to the identical C and J in
the full residual equation. This statement also covers empty C. -/
theorem middle_zero_phase46_reverse_carry_zero
    (C J : List Nat) (hC : bounded C) (hJ : bounded J)
    (hCr : exitCarry C.reverse 1=1)
    (hMap : J=middleZeroPhase46Tail C) :
    exitCarry J.reverse 1=0 := by
  have hCrev : bounded C.reverse := by
    intro x hx
    exact hC x (List.mem_reverse.mp hx)
  have hJrev : bounded J.reverse := by
    intro x hx
    exact hJ x (List.mem_reverse.mp hx)
  have hWord : J.reverse=wordOne C.reverse (4+exitCarry C 0) :=
    (congrArg List.reverse hMap).trans (reverse_middle_zero_phase46_tail C)
  have hTarget : bounded (wordOne C.reverse (4+exitCarry C.reverse.reverse 0)) := by
    simpa only [List.reverse_reverse,hWord] using hJrev
  have hout := one_inlet_four_pad_source_one_target_zero C.reverse hCrev hCr hTarget
  have hout' : exitCarry (wordOne C.reverse (4+exitCarry C 0)) 1=0 := by
    simpa only [List.reverse_reverse] using hout
  exact (congrArg (fun X : List Nat => exitCarry X 1) hWord).trans hout'

theorem middle_ten_eleven_trace_impossible
    (Q : Nat → List Nat) (hTrace : MiddleTenElevenTrace Q) : False := by
  obtain ⟨P,C,J,V,T,h45,h46,h47,h48,h49,hP,hC,hJ,hV,hT,
    hPne,hCne,hJne,hVne,hTne,hPr,hCr,hJr,hUreverse,
    hPf,hJf,hTf,hCword,hVword,hVlen,hMapOne,hMapEleven,
    hMapFull46,hMapCut48,hMapFull48⟩ := hTrace
  have hJmap : J=middleZeroPhase46Tail C :=
    (List.cons.inj (hMapOne.trans (one_phase46_nine_complete_factor C hCr))).2
  have hZero := middle_zero_phase46_reverse_carry_zero C J hC hJ hCr hJmap
  exact (by decide : (1:Nat)≠0) (hJr.symm.trans hZero)

/-- The complete middle producer is retained while its o10/t11 arm
is excluded by the same residual source and target carry ports. -/
theorem eleven_one_middle_ten_exclusion
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q) :
    ElevenOneMiddleActualTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠10 := by
  refine ⟨hMiddle,?_⟩
  intro ho
  exact middle_ten_eleven_trace_impossible Q
    (eleven_one_middle_ten_eleven_sources Q hMiddle ho).2

theorem returning_phase43_seven_eight_eleven_one_middle_ten_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_ten_eleven Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact middle_ten_eleven_trace_impossible Q (hKeep.2 h11 hone hTargets ho).2

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
  ((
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
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_eleven Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact middle_ten_eleven_trace_impossible Q (hKeep.2 h11 hone hTargets ho).2

end PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.one_inlet_four_pad_source_one_target_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.one_phase46_nine_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.reverse_middle_zero_phase46_tail
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.middle_zero_phase46_reverse_carry_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.middle_ten_eleven_trace_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.eleven_one_middle_ten_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.returning_phase43_seven_eight_eleven_one_middle_ten_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_exclusion
