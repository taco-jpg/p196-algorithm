import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixRefined

/-! The complete actual phase44 map excludes the t10/fourth10 boundary.
All original physical predicates and terminal16 equations are retained.
Source-only construction; no compiler or kernel execution has occurred. -/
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

open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages


open PhaseFortyThreeSevenEightElevenOneTenPreimages

open PhaseFortyThreeSevenEightElevenOneTenTen
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ

namespace PhaseFortyThreeSevenEightElevenOneTenTenExclusion

/-- This arithmetic is isolated from all actual-word contexts. -/
private theorem nine_zero_following_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=0) : r=0 := by
  omega

private theorem ten_output_zero_source (b r : Nat) (hr : r≤1)
    (hquot : (b+r)/10=0) (hhead : (b+1)%10+9=10) : b=0 := by
  omega

private theorem mod_binary_sum_le_ten (a r v : Nat) (hr : r≤1)
    (h : a%10+r=v) : v≤10 := by
  have hm : a%10<10 := Nat.mod_lt a (by decide)
  omega

/-- The complete terminal16 cut is retained. An empty B would have
head18. After the actual head0 is established, an empty following
suffix contributes terminal8; a nonempty suffix contributes one
decimal digit plus its actual reverse-zero carry. -/
theorem nine_zero_ten_following_head_upper
    (B V : List Nat) (v : Nat) (hB : bounded B)
    (hBr : exitCarry B.reverse 0=0)
    (hmap : nineZeroFiftyTail B=(10::v::V)++[16]) : v≤10 := by
  cases B with
  | nil =>
    have hbad : (18:Nat)=10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [nineZeroFiftyTail,digits,exitCarry,List.reverse_nil,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        List.nil_append,List.cons_append,Nat.reduceAdd] using hh
    exact False.elim ((by decide : (18:Nat)≠10) hbad)
  | cons b C =>
    have hC : bounded C := by
      intro x hx
      exact hB x (List.mem_cons_of_mem b hx)
    have hr : exitCarry C.reverse 0≤1 :=
      exit_bound C.reverse 0 (by decide)
        (fun x hx => hC x (List.mem_reverse.mp hx))
    have hquot : (b+exitCarry C.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hhead : (b+1)%10+9=10 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [nineZeroFiftyTail,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using hh
    have hb0 : b=0 := ten_output_zero_source b (exitCarry C.reverse 0)
      hr hquot hhead
    subst b
    have hmod : (0+exitCarry C.reverse 0)%10=exitCarry C.reverse 0 := by
      simpa only [Nat.zero_add] using
        (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hr (by decide : (1:Nat)<10)))
    have hfull := hmap
    unfold nineZeroFiftyTail at hfull
    rw [ffba_seven_eight_reverse_digits_cons 0 C 0,hmod] at hfull
    cases C with
    | nil =>
      have hv : (8:Nat)=v := by
        have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
        simpa only [digits,exitCarry,List.reverse_nil,List.cons_append,
          List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
          List.nil_append,List.tail_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
          Nat.zero_add] using hh
      simpa only [←hv] using (by decide : (8:Nat)≤10)
    | cons a D =>
      have hv : a%10+exitCarry (a::D).reverse 0=v := by
        have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
        simpa only [digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,Nat.add_zero] using hh
      exact mod_binary_sum_le_ten a (exitCarry (a::D).reverse 0) v hr hv

/-- Reuse the already reviewed nine/zero factor. The phase44 leading
coefficient is5, but its entire tail is definitionally the same
nineZeroFiftyTail, including terminal16 and the actual inlets. -/
theorem phase44_five_ten_third_upper
    (M V : List Nat) (v : Nat) (hM : bounded M)
    (hM9 : M.headD 0=9) (hMr : exitCarry M.reverse 0=0)
    (hmap : sevenFollowingResidual M 1=(5::10::v::V)++[16]) : v≤10 := by
  cases M with
  | nil =>
    have hbad : (0:Nat)=9 := by
      simpa only [List.headD_nil] using hM9
    exact False.elim ((by decide : (0:Nat)≠9) hbad)
  | cons m B =>
    have hm9 : m=9 := by simpa only [List.headD_cons] using hM9
    subst m
    have hB : bounded B := by
      intro x hx
      exact hM x (List.mem_cons_of_mem 9 hx)
    have hr : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hquot : (9+exitCarry B.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hMr
    have hBr : exitCarry B.reverse 0=0 :=
      nine_zero_following_port (exitCarry B.reverse 0) hr hquot
    have hfactor := ffba_six_phase50_nine_zero_factor B hBr
    have hcut : nineZeroFiftyTail B=(10::v::V)++[16] := by
      calc
        nineZeroFiftyTail B=(twoFiftyResidual (9::B)).tail := by
          simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
        _=(sevenFollowingResidual (9::B) 1).tail := rfl
        _=(10::v::V)++[16] := by
          simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hmap
    exact nine_zero_ten_following_head_upper B V v hB hBr hcut

/-- The Q45 word from the complete earlier trace is literally the same
word as the boundary trace. The actual phase44 source ports are read
from the full opening facts; no local-window realization is assumed. -/
theorem ten_ten_phase44_boundary_impossible
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hEight : SevenEightOpeningFacts Q) (hBoundary : TenTenBoundaryTrace Q) :
    False := by
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    hMap44,hMap46,hMap48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  obtain ⟨V,C,J,F,S,h45new,hBoundaryRest⟩ := hBoundary
  have hWword : W=5::10::14::V :=
    (List.cons.inj (List.cons.inj (h45.symm.trans h45new)).2).2
  have hM9 : M.headD 0=9 := by
    simpa only [h44word,List.tail_cons] using hEight.2.2.1
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44word,List.tail_cons] using hEight.2.2.2.1
  have hfull : sevenFollowingResidual M 1=(5::10::14::V)++[16] := by
    simpa only [hWword] using hMap44
  have hbound : (14:Nat)≤10 :=
    phase44_five_ten_third_upper M V 14 hM hM9 hMr hfull
  exact (by decide : ¬((14:Nat)≤10)) hbound

theorem returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0≠10) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary Q h hsix hp hk7 h8
  have hOpen := returning_phase43_seven_eight_opening_five Q h hsix hp hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  have hEight : SevenEightOpeningFacts Q := hOpen.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  have hBoundary : TenTenBoundaryTrace Q := (hKeep.2 h11 hc1 ht10 ho10).1.2
  exact ten_ten_phase44_boundary_impossible Q hEarlier hEight hBoundary

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0≠10) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary Q h P hrow12 h9 hk7 h8
  have hOpen := returning_phase12_two_second9_seven_eight_opening_five Q h P hrow12 h9 hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  have hEight : SevenEightOpeningFacts Q := hOpen.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  have hBoundary : TenTenBoundaryTrace Q := (hKeep.2 h11 hc1 ht10 ho10).1.2
  exact ten_ten_phase44_boundary_impossible Q hEarlier hEight hBoundary

#print axioms nine_zero_ten_following_head_upper
#print axioms phase44_five_ten_third_upper
#print axioms ten_ten_phase44_boundary_impossible
#print axioms returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_exclusion
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_exclusion
end PhaseFortyThreeSevenEightElevenOneTenTenExclusion
end UniformCapLeftTailDynamics
