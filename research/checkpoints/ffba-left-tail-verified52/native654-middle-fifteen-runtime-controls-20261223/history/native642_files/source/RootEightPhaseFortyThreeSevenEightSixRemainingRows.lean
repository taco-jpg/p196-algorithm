import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightTenFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated

/-! The actual second8 inner and late maps exclude the r10 row and the
remaining phase53 head12 row. Both complete terminal maps use the same
Q53 suffix. All original physical conclusions are retained. This source
and its new suppliers remain uncompiled and independently unreviewed. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads

open PhaseFortyThreeSevenEightTwelveBound

open PhaseFortyThreeSevenEightTenFollowing PhaseFortyThreeSevenSixZeroLateRepeated

namespace PhaseFortyThreeSevenEightSixRemainingRows

abbrev SevenEightSixRemainingRowsFacts (Q : Nat → List Nat) : Prop :=
  ((Q 49).tail.tail.headD 0=11 ∨ (Q 49).tail.tail.headD 0=12) ∧
  ((Q 49).tail.tail.headD 0=11 →
    exitCarry (Q 51).tail.tail.tail.reverse 1=0) ∧
  ((Q 53).tail.tail.headD 0=11 ∨ (Q 53).tail.tail.headD 0=13 ∨
    (Q 53).tail.tail.headD 0=15 ∨ (Q 53).tail.tail.headD 0=16 ∨
    (Q 53).tail.tail.headD 0=17 ∨ (Q 53).tail.tail.headD 0=18) ∧
  (Q 53).tail.tail.headD 0≠10 ∧ (Q 53).tail.tail.headD 0≠12

/-- Project the remaining cases of the existing complete ten-row predicate. -/
private theorem remaining_row_projection
    (r c x u z f s d : Nat) (h : EightLeadingRows r c x u z f s d)
    (hr10 : r≠10) (hr13 : r≠13) (hs12 : s≠12) (hs14 : s≠14) :
    (r=11 ∨ r=12) ∧ (r=11 → z=0) ∧
      (s=11 ∨ s=13 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18) ∧ s≠10 ∧ s≠12 := by
  rcases h with h10 | h11a | h11b | h11c | h11d |
    h12a | h12b | h12c | h12d | h13
  · exact False.elim (hr10 h10.1)
  · rcases h11a with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · exact False.elim (hs12 h11b.2.2.2.2.2.2)
  · rcases h11c with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · exact False.elim (hs14 h11d.2.2.2.2.2.2)
  · rcases h12a with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · rcases h12b with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · rcases h12c with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · rcases h12d with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    decide
  · exact False.elim (hr13 h13.1)

theorem seven_eight_six_remaining_rows
    (Q : Nat → List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLate : FiftySixSixtyTrace Q)
    (hRows : FiftySixSixtyHeadRows Q) :
    (SevenEightLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q := by
  have hPrior := seven_eight_following_twelve_bound Q hLeading hSixty hLate hRows
  have hLeadingKeep := hLeading
  obtain ⟨r,x,T,B,U,F,W,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hW,hTne,hBne,hUne,hFne,hWne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hWr,hWf,hBT,hUB,hFU,hWF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hWhead,hLeadingRows⟩ := hLeading
  obtain ⟨z0,s0,t0,q0,a0,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hRc,hXc,hJc,hYc,hSc,hTc,hTnec,hVc,hBc,hBnec,
    htc,hqc,hSrc,hTfc,hBfc,hVdefc,hac,hdc,h54mapc,hBlenc,
    h50mapc,h52mapc,hrow60,hrow52,hrow50⟩ := hSixty
  have hSactual : S0=5::W := (List.cons.inj (h53c.symm.trans h53)).2
  have hSTactual : s0::T0=5::W := hSTc.symm.trans hSactual
  have hs5 : s0=5 := (List.cons.inj hSTactual).1
  have hTsame : T0=W := (List.cons.inj hSTactual).2
  have hChosen : t0=1 ∧ q0=0 ∧ a0=11 ∧ d0=3 := by
    rcases hrow60 with h5 | h7 | h7 | h7
    · exact h5.2
    all_goals exact False.elim ((by decide : (5 : Nat)≠7) (hs5.symm.trans h7.1))
  rcases hChosen with ⟨ht1,hq0,ha11,hd3⟩
  have hVsame : V0=aligned W 0 1 := by
    simpa only [hTsame] using hVdefc
  have h54 : phase54Prefix (11::V0)=11::B0 := by
    simpa only [ha11] using h54mapc
  have hQ56 : Q 56=3::aligned B0 1 0 := by
    simpa only [hd3] using h56c
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,hMap56,h57f,h57r,
    h58aligned,hMap58,h59f,h59r,h60aligned,hMap60⟩ := hLate
  have hI : bounded (aligned B0 1 0) := by
    intro a ha
    apply h56b a
    rw [hQ56]
    exact List.mem_cons_of_mem 3 ha
  have h56 : phase56Prefix (3::aligned B0 1 0)=Q 57++[16] := by
    simpa only [hQ56] using hMap56
  have hQ56head : (Q 56).headD 0=3 := by
    simp only [hQ56,List.headD_cons]
  have hPorts : exitCarry (Q 57).tail.reverse 1=1 ∧
      exitCarry (Q 59).tail.reverse 1=1 := by
    change FiftySixSixtyRows ((Q 56).headD 0)
      (exitCarry (Q 56).tail.reverse 0) ((Q 57).headD 0)
      (exitCarry (Q 57).tail.reverse 1) ((Q 58).headD 0)
      ((Q 59).headD 0) (exitCarry (Q 59).tail.reverse 1)
      ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0) at hRows
    rw [hQ56head] at hRows
    rcases hRows with h9 | h1or10 | h3or12
    · exact False.elim ((by decide : (3 : Nat)≠9) h9.1)
    · rcases h1or10.1 with h1 | h10
      · exact False.elim ((by decide : (3 : Nat)≠1) h1)
      · exact False.elim ((by decide : (3 : Nat)≠10) h10)
    · exact ⟨h3or12.2.2.1,h3or12.2.2.2.2.2.1⟩
  have hNoR10 : r≠10 := by
    intro hr10
    have hActual10 : (Q 49).tail.tail.headD 0=10 := by
      simpa only [h49,List.tail_cons,List.headD_cons] using hr10
    have hSmall := seven_eight_ten_following_sources Q hLeadingKeep hActual10
    obtain ⟨B1,A1,G1,V1,h50v,h51v,h52v,h53v,hRest⟩ := hSmall.2.1
    have hWactual : W=10::V1 :=
      (List.cons.inj (List.cons.inj (h53.symm.trans h53v)).2).2
    have hHead : W.headD 0=10 := by simp only [hWactual,List.headD_cons]
    have hFollowing := phase52_fiftyeight_head_ten_following
      F W V0 B0 (Q 57) (Q 58) (Q 59) hF hW hVc hBc hI h57b h58b h59b
      hFne hFr hHead hWhead hCut52 hVsame h54 h56 hPorts.1
      h58aligned hMap58 hPorts.2
    have hActualSmall : W.tail.headD 0≤4 := by
      simpa only [h53,List.tail_cons] using hSmall.2.2.1
    have hbad : (10 : Nat)≤4 := by
      simpa only [hFollowing.1] using hActualSmall
    exact (by decide : ¬ (10 : Nat)≤4) hbad
  have hNoS12 : W.headD 0≠12 := by
    intro hHead
    exact phase52_fiftyeight_head_twelve_impossible
      F W V0 B0 (Q 57) (Q 58) (Q 59) hF hW hVc hBc hI h57b h58b h59b
      hFne hFr hHead hWhead hCut52 hVsame h54 h56 hPorts.1
      h58aligned hMap58 hPorts.2
  have hNoR13 : r≠13 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hPrior.2.2.2.2.1
  have hNoS14 : W.headD 0≠14 := by
    simpa only [h53,List.tail_cons] using hPrior.2.2.2.2.2.2.2.1
  have hSix := remaining_row_projection r (exitCarry T.reverse 0) x (U.headD 0)
    (exitCarry U.tail.reverse 1) (F.headD 0) (W.headD 0)
    (exitCarry F.tail.reverse 1) hLeadingRows hNoR10 hNoR13 hNoS12 hNoS14
  refine ⟨hPrior,?_⟩
  simpa only [SevenEightSixRemainingRowsFacts,h49,h51,h53,
    List.tail_cons,List.headD_cons] using hSix

theorem returning_phase43_seven_eight_six_remaining_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q := by
  have hKeep := returning_phase43_seven_eight_ten_following Q h hsix hp hk7 h8
  have hLeadingParent := hKeep.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  have hSixty : ThreeSixtySourceTrace Q := hLeadingParent.1.1.1.2.2.2
  have hLate : FiftySixSixtyTrace Q := hLeadingParent.1.1.1.1.2.2.1
  have hRows : FiftySixSixtyHeadRows Q := hLeadingParent.1.1.1.1.2.2.2.1
  have hNew := seven_eight_six_remaining_rows Q hLeading hSixty hLate hRows
  exact ⟨hKeep,hNew.2⟩

theorem returning_phase12_two_second9_seven_eight_six_remaining_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q := by
  have hKeep := returning_phase12_two_second9_seven_eight_ten_following Q h P hrow12 h9 hk7 h8
  have hLeadingParent := hKeep.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  have hSixty : ThreeSixtySourceTrace Q := hLeadingParent.1.1.1.2.2.2
  have hLate : FiftySixSixtyTrace Q := hLeadingParent.1.1.1.1.2.2.1
  have hRows : FiftySixSixtyHeadRows Q := hLeadingParent.1.1.1.1.2.2.2.1
  have hNew := seven_eight_six_remaining_rows Q hLeading hSixty hLate hRows
  exact ⟨hKeep,hNew.2⟩

end PhaseFortyThreeSevenEightSixRemainingRows
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixRemainingRows.seven_eight_six_remaining_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixRemainingRows.returning_phase43_seven_eight_six_remaining_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixRemainingRows.returning_phase12_two_second9_seven_eight_six_remaining_rows
