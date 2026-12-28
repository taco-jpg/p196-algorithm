import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
import Lean.PrivateName
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined

/-! Retain the complete same-word phase54 map. Its second cell forces
B.tail.reverse0 to exit1 in the q=r=0 row, so actual Q56 second17
is impossible. Both complete physical parent returns remain literal.
No additional physical or nonempty-suffix premise is introduced. -/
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

macro "ffba_sixteen_phase54_cut_word" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord))

macro "ffba_sixteen_phase54_cut_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord_cons))

namespace PhaseFortyThreeSevenEightElevenOneSixteenSixtyNoSeventeen

/-- The complete cut includes its terminal pad, even when W is empty. -/
private theorem phase54_six_nine_factor (W : List Nat)
    (hW : bounded (9::W)) :
    phase54Prefix (11::6::9::W)=
      11::8::(15+exitCarry (9::W).reverse 0)::
        ffba_sixteen_phase54_cut_word W 0 0 (2+exitCarry W 0)
          ((9+exitCarry W.reverse 0)%10) := by
  have hs : exitCarry (9::W).reverse 0≤1 :=
    exit_bound (9::W).reverse 0 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
  have hvr : exitCarry (6::9::W).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (9::W).reverse 0)/10=0
    omega
  have hwhole : exitCarry (11::6::9::W).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry (6::9::W).reverse 0)/10=1
    simp only [hvr,Nat.reduceAdd,Nat.reduceDiv]
  have hm : (6+exitCarry (9::W).reverse 0)%10=
      6+exitCarry (9::W).reverse 0 := by omega
  have hcell : 9+(6+exitCarry (9::W).reverse 0)=
      15+exitCarry (9::W).reverse 0 := by omega
  change ffba_sixteen_phase54_cut_word (11::6::9::W) 1 0
    (2+exitCarry (11::6::9::W) 1)
    (8+exitCarry (11::6::9::W).reverse 0)=_
  rw [hwhole,ffba_sixteen_phase54_cut_cons,
    ffba_sixteen_phase54_cut_cons,ffba_sixteen_phase54_cut_cons]
  simp only [hvr,hm,hcell,exitCarry,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

/-- The q=r=0 row has two actual V cells. The full following B word
therefore has second cell15 or16, forcing its actual tail outlet1. -/
theorem sixteen_phase54_zero_pair_port
    (H V B : List Nat) (hV : bounded V) (hB : bounded B)
    (hVdef : V=N152CarrySeparation.NeutralRunInverse.aligned
      (13::9::H) 0 1)
    (hHr : exitCarry H.reverse 1=0)
    (hmap : phase54Prefix (11::V)=11::B) :
    exitCarry B.tail.reverse 0=1 ∧
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0=18 := by
  let W := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
  have h9r : exitCarry (9::H).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry H.reverse 1)/10=0
    rw [hHr] <;> decide
  have hVword : V=6::9::W := by
    simp only [hVdef,aligned_cons,h9r,hHr,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,W]
  have h9W : bounded (9::W) := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem 6 hx
  let s := exitCarry (9::W).reverse 0
  let R := ffba_sixteen_phase54_cut_word W 0 0 (2+exitCarry W 0)
    ((9+exitCarry W.reverse 0)%10)
  have hs : s≤1 := exit_bound (9::W).reverse 0 (by decide)
    (fun x hx => h9W x (List.mem_reverse.mp hx))
  have hfactor : phase54Prefix (11::6::9::W)=11::8::(15+s)::R := by
    simpa only [s,R] using phase54_six_nine_factor W h9W
  have hfull : phase54Prefix (11::6::9::W)=11::B := by
    simpa only [hVword] using hmap
  have hBword : B=8::(15+s)::R :=
    (List.cons.inj (hfull.symm.trans hfactor)).2
  have hR : bounded R := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem (15+s) hx)
  have ht : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hu : exitCarry B.tail.reverse 0=1 := by
    simp only [hBword,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
    omega
  have hBne : B≠[] := by
    intro hz
    have hbad := hBword.symm.trans hz
    cases hbad
  have hb : B.headD 0=8 := by simp only [hBword,List.headD_cons]
  have hhead := ffba_seven_even_aligned_head B
    (N152CarrySeparation.NeutralRunInverse.aligned B 1 0) 1 0 hBne rfl
  rw [hb,hu] at hhead
  have hd : (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0=18 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hhead
  exact ⟨hu,hd⟩

/-- The entire same-Q coupled trace is retained. The surviving actual
Q56 second cell is9 or18; the former loose17 alternative is removed. -/
theorem sixteen_sixty_second_head
    (Q : Nat → List Nat) (hCoupled : SixteenSixtyCoupledTrace Q) :
    SixteenSixtyCoupledTrace Q ∧
      ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18) := by
  have hKeep := hCoupled
  obtain ⟨H,V,B,q,r,c,u,h53,h54,h55,h56,hH,hV,hB,hHne,hVne,hBne,
    hq,hr,hc,hu,hrdef,hcdef,hudef,hVdef,hVr,hBr,hBf,hmap54,hBlen,
    hv,hb,hRows⟩ := hCoupled
  refine ⟨hKeep,?_⟩
  rcases hRows with hzero | hone
  · have hq0 : q=0 := hzero.1
    have hr0 : r=0 := hzero.2.1
    have hHr : exitCarry H.reverse 1=0 := hrdef.symm.trans hr0
    have hVzero : V=N152CarrySeparation.NeutralRunInverse.aligned
        (13::9::H) 0 1 := by
      simpa only [hq0,Nat.reduceAdd] using hVdef
    have hport := sixteen_phase54_zero_pair_port H V B hV hB hVzero hHr hmap54
    right
    simpa only [h56,List.tail_cons] using hport.2
  · exact Or.inl hone.2.2.2.2

/-- Keep the entire physical parent result before the new actual head restriction. -/
theorem returning_phase43_seven_eight_eleven_one_sixteen_sixty_no_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      SixteenSixtyCoupledTrace Q ∧
        ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18)) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_sixty Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_sixty_second_head Q (hKeep.2 h11 hone h16).2.2

/-- Keep the entire physical parent result before the new actual head restriction. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_no_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      SixteenSixtyCoupledTrace Q ∧
        ((Q 56).tail.headD 0=9 ∨ (Q 56).tail.headD 0=18)) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_sixty_second_head Q (hKeep.2 h11 hone h16).2.2

#print axioms sixteen_phase54_zero_pair_port
#print axioms sixteen_sixty_second_head
#print axioms returning_phase43_seven_eight_eleven_one_sixteen_sixty_no_seventeen
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_no_seventeen
end PhaseFortyThreeSevenEightElevenOneSixteenSixtyNoSeventeen
end UniformCapLeftTailDynamics
