import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenEarlierPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal

/-! The full phase42 equation excludes the o17 ancestor with Q43 third9.
Both old physical producers and complete earlier records remain.
Source-only; no original196 witness or complete o17 exclusion is claimed. -/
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



open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources
open PhaseFortyThreeSevenEightElevenOneTenSeventeen
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion


open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenSevenPreimages PhaseThirtyEightFortyPrefix
open PhaseThirtyNinePrefixFilters

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining

namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo

private theorem twelve_following_not_thirteen (y r : Nat) (hr : r≤1)
    (h : (y+1)%10+(12+r)%10=13) : False := by
  omega

/-- The whole terminal4 map excludes second13 after an actual source12.
The empty source tail emits [9,5], with the true forward inlet1. -/
theorem phase42_twelve_thirteen_impossible
    (Y R : List Nat) (hY : bounded Y)
    (hmap : phase42AfterFifteen (12::Y)=(9::13::R)++[4]) : False := by
  cases Y with
  | nil =>
    have hh := congrArg (fun Z : List Nat => Z.tail.headD 0) hmap
    have hbad : (5:Nat)=13 := by
      change (5:Nat)=13 at hh
      exact hh
    exact (by decide : (5:Nat)≠13) hbad
  | cons y A =>
    have hYr : exitCarry (y::A).reverse 0≤1 :=
      exit_bound (y::A).reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hsecond : (y+1)%10+(12+exitCarry (y::A).reverse 0)%10=13 := by
      have hh := congrArg (fun Z : List Nat => Z.tail.headD 0) hmap
      simpa only [phase42AfterFifteen,digits,exitCarry,
        phase39_prefix_reverse_digits,List.cons_append,List.zipWith_cons_cons,
        List.tail_cons,List.headD_cons,List.reverse_cons,
        N152CarrySeparation.NeutralRunInverse.digits_append,
        List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
        exit_append,Nat.reduceAdd,Nat.reduceDiv] using hh
    exact twelve_following_not_thirteen y (exitCarry (y::A).reverse 0) hYr hsecond

abbrev MiddleSeventeenPhase42Selection (Q : Nat → List Nat) : Prop :=
  (Q 43).tail.tail.headD 0=14 ∧
    exitCarry (Q 43).tail.tail.tail.tail.reverse 0=0 ∧
    (Q 39).tail.tail.headD 0=11 ∧
    (Q 40).tail.tail.headD 0=3 ∧
    (Q 41).tail.tail.headD 0=8 ∧
    exitCarry (Q 41).tail.tail.tail.reverse 1=1 ∧
    (Q 42).tail.tail.headD 0=17

abbrev MiddleSeventeenPhase42JoinedTrace (Q : Nat → List Nat) : Prop :=
  (MiddleSeventeenPhase44Trace Q ∧ SixteenThirteenPhase38Trace Q ∧
    SevenPhase42LowerTrace Q) ∧ MiddleSeventeenPhase42Selection Q

/-- The SAME phase42 word rules out the l9 row. The complete phase44,
phase38 and lower42 producers remain, including every terminal map. -/
theorem middle_seventeen_phase42_selection
    (Q : Nat → List Nat) (hPhase44 : MiddleSeventeenPhase44Trace Q)
    (hNew : SixteenThirteenPhase38Trace Q)
    (hLower : SevenPhase42LowerTrace Q) :
    MiddleSeventeenPhase42JoinedTrace Q := by
  have hKeep : MiddleSeventeenPhase44Trace Q ∧
      SixteenThirteenPhase38Trace Q ∧ SevenPhase42LowerTrace Q :=
    ⟨hPhase44,hNew,hLower⟩
  obtain ⟨l,R,M,A,S,h43,h44,h45,hR,hM,hA,hS,hRne,hRows,hRf,hSf,
    hMshape,hMword,hAword,hFull44,hCut44,hAR,hSR⟩ := hPhase44
  obtain ⟨C,N,L,h41word,hCactual,hCne,hCf,hCr,hNword,
    hN,hNne,h42word,h43word,hL,hLne,hMap42,hRes42,
    hNC,hLN,hLowL,hLowQ⟩ := hLower
  have hLSame : L=l::13::R :=
    (List.cons.inj (List.cons.inj (h43word.symm.trans h43)).2).2
  have hNot9 : l≠9 := by
    intro hl9
    have hActual9 : (Q 43).tail.tail.headD 0=9 := by
      simp only [h43,hl9,List.tail_cons,List.headD_cons]
    have hN12 : (Q 42).tail.tail.headD 0=12 := by
      rcases hNew.2 with h10 | h11
      · exact h10.2.2.2.2.1
      · have hActual14 : (Q 43).tail.tail.headD 0=14 := h11.2.2.2.2.2
        omega
    have hNhead : N.headD 0=12 := by
      simpa only [h42word,List.tail_cons] using hN12
    obtain ⟨n,Y,hNcons⟩ := List.exists_cons_of_ne_nil hNne
    have hn : n=12 := by
      simpa only [hNcons,List.headD_cons] using hNhead
    have hNshape : N=12::Y := by simpa only [hn] using hNcons
    have hY : bounded Y := by
      intro x hx
      apply hN x
      rw [hNshape]
      exact List.mem_cons_of_mem 12 hx
    have hCut : phase42AfterFifteen (12::Y)=(9::13::R)++[4] := by
      simpa only [hNshape,hLSame,hl9] using hRes42
    exact phase42_twelve_thirteen_impossible Y R hY hCut
  have hSelect : l=14 ∧ exitCarry R.reverse 0=0 := by
    rcases hRows with h9 | h14
    · exact False.elim (hNot9 h9.1)
    · exact h14
  have hActual14 : (Q 43).tail.tail.headD 0=14 := by
    simpa only [h43,List.tail_cons,List.headD_cons] using hSelect.1
  have hActualR : exitCarry (Q 43).tail.tail.tail.tail.reverse 0=0 := by
    simpa only [h43,List.tail_cons] using hSelect.2
  have hEarlierSelected :
      (Q 39).tail.tail.headD 0=11 ∧
      (Q 40).tail.tail.headD 0=3 ∧
      (Q 41).tail.tail.headD 0=8 ∧
      exitCarry (Q 41).tail.tail.tail.reverse 1=1 ∧
      (Q 42).tail.tail.headD 0=17 := by
    rcases hNew.2 with h10 | h11
    · have hActual9 : (Q 43).tail.tail.headD 0=9 := h10.2.2.2.2.2
      omega
    · exact ⟨h11.1,h11.2.1,h11.2.2.1,h11.2.2.2.1,h11.2.2.2.2.1⟩
  exact ⟨hKeep,hActual14,hActualR,hEarlierSelected⟩

theorem returning_phase43_seven_eight_eleven_one_middle_seventeen_phase42
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase44Trace Q)) ∧ ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase42JoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_seventeen_phase44 Q h hsix hp hk7 h8
  have hNo := returning_phase43_seven_seven_no_eight Q h hsix hp hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hone hTargets ho
  have hRaw : MiddleSeventeenPhase44Trace Q := hKeep.2 h11 hone hTargets ho
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨l,R,M,A,S,h43,h44,h45,hRest⟩ := hRaw
    simp only [h45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_seventeen_phase42_selection Q hRaw hNew.2 hNo.1.1.1.1.1.2.1

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase42
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((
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
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase44Trace Q)) ∧ ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenPhase42JoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase44 Q h P hrow12 h9 hk7 h8
  have hNo := returning_phase12_two_second9_seven_seven_no_eight Q h P hrow12 h9 hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hone hTargets ho
  have hRaw : MiddleSeventeenPhase44Trace Q := hKeep.2 h11 hone hTargets ho
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨l,R,M,A,S,h43,h44,h45,hRest⟩ := hRaw
    simp only [h45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_seventeen_phase42_selection Q hRaw hNew.2 hNo.1.1.1.1.1.2.2.1

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo.phase42_twelve_thirteen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo.middle_seventeen_phase42_selection
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo.returning_phase43_seven_eight_eleven_one_middle_seventeen_phase42
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo.returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase42
