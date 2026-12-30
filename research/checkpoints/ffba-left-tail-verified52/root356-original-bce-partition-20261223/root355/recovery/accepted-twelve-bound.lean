import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateHeads

/-! The actual second8 phase52/54/56 words satisfy the generic late
 head9/head14 obstruction. This removes the r=13 boundary and the
 r=11/reverse0-outlet1/following-reverse1-outlet1 row. All four parent
 traces and both physical producers remain intact. Native verification
 is pending. -/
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

namespace PhaseFortyThreeSevenEightTwelveBound

theorem seven_eight_following_twelve_bound
    (Q : Nat → List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLate : FiftySixSixtyTrace Q)
    (hRows : FiftySixSixtyHeadRows Q) :
    SevenEightLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0) := by
  have hLeadingKeep := hLeading
  have hSixtyKeep := hSixty
  have hLateKeep := hLate
  have hRowsKeep := hRows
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
    all_goals omega
  rcases hChosen with ⟨ht1,hq0,ha11,hd3⟩
  have hBr : exitCarry B0.reverse 0=0 := hqc.symm.trans hq0
  have hVsame : V0=aligned W 0 1 := by
    simpa only [hTsame] using hVdefc
  have h54 : phase54Prefix (11::V0)=11::B0 := by
    simpa only [ha11] using h54mapc
  have hQ56 : Q 56=3::aligned B0 1 0 := by
    simpa only [hd3] using h56c
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,hMap56,hLateRest⟩ := hLate
  have hI : bounded (aligned B0 1 0) := by
    intro a ha
    apply h56b a
    rw [hQ56]
    exact List.mem_cons_of_mem 3 ha
  have h56 : phase56Prefix (3::aligned B0 1 0)=Q 57++[16] := by
    simpa only [hQ56] using hMap56
  have hQ56head : (Q 56).headD 0=3 := by
    simp only [hQ56,List.headD_cons]
  have hport : exitCarry (Q 57).tail.reverse 1=1 := by
    change FiftySixSixtyRows ((Q 56).headD 0)
      (exitCarry (Q 56).tail.reverse 0) ((Q 57).headD 0)
      (exitCarry (Q 57).tail.reverse 1) ((Q 58).headD 0)
      ((Q 59).headD 0) (exitCarry (Q 59).tail.reverse 1)
      ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0) at hRows
    rw [hQ56head] at hRows
    rcases hRows with h9 | h1or10 | h3or12
    · omega
    · rcases h1or10.1 with h1 | h10 <;> omega
    · exact h3or12.2.2.1
  have hNoHeads : ¬ (W.headD 0=9 ∨ W.headD 0=14) := by
    intro hCandidates
    exact phase52_fiftysix_nine_fourteen_impossible
      F W V0 B0 (Q 57) hF hW hVc hBc hI h57b hFne hFr
      hCandidates hWhead hWr hVsame hBr hCut52 h54 h56 hport
  have hNoNine : W.headD 0≠9 := fun hh => hNoHeads (Or.inl hh)
  have hNoFourteen : W.headD 0≠14 := fun hh => hNoHeads (Or.inr hh)
  have hRne : r≠13 := by
    intro hr13
    have hNine : W.headD 0=9 := by
      rcases hLeadingRows with h10 | h11a | h11b | h11c | h11d |
        h12a | h12b | h12c | h12d | h13
      all_goals omega
    exact hNoNine hNine
  have hRle : r≤12 := by omega
  have hElevenPort : r=11 → exitCarry T.reverse 0=1 →
      exitCarry U.tail.reverse 1=0 := by
    intro hr11 hc1
    rcases hLeadingRows with h10 | h11a | h11b | h11c | h11d |
      h12a | h12b | h12c | h12d | h13
    all_goals omega
  refine ⟨hLeadingKeep,hSixtyKeep,hLateKeep,hRowsKeep,?_,?_,?_,?_,?_⟩
  · simpa only [h49,List.tail_cons,List.headD_cons] using hRne
  · simpa only [h49,List.tail_cons,List.headD_cons] using hRle
  · simpa only [h53,List.tail_cons] using hNoNine
  · simpa only [h53,List.tail_cons] using hNoFourteen
  · simpa only [h49,h51,List.tail_cons,List.headD_cons] using hElevenPort

theorem returning_phase43_seven_eight_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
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
        exitCarry (Q 51).tail.tail.tail.reverse 1=0) := by
  have hKeep := returning_phase43_seven_eight_leading_sources Q h hsix hp hk7 h8
  have hLeading : SevenEightLeadingTrace Q := hKeep.2.1
  have hSixty : ThreeSixtySourceTrace Q := hKeep.1.1.1.2.2.2
  have hLate : FiftySixSixtyTrace Q := hKeep.1.1.1.1.2.2.1
  have hRows : FiftySixSixtyHeadRows Q := hKeep.1.1.1.1.2.2.2.1
  have hNew := seven_eight_following_twelve_bound Q hLeading hSixty hLate hRows
  exact ⟨hKeep,hNew.2.2.2.2⟩

theorem returning_phase12_two_second9_seven_eight_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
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
        exitCarry (Q 51).tail.tail.tail.reverse 1=0) := by
  have hKeep := returning_phase12_two_second9_seven_eight_leading_sources Q h P hrow12 h9 hk7 h8
  have hLeading : SevenEightLeadingTrace Q := hKeep.2.1
  have hSixty : ThreeSixtySourceTrace Q := hKeep.1.1.1.2.2.2
  have hLate : FiftySixSixtyTrace Q := hKeep.1.1.1.1.2.2.1
  have hRows : FiftySixSixtyHeadRows Q := hKeep.1.1.1.1.2.2.2.1
  have hNew := seven_eight_following_twelve_bound Q hLeading hSixty hLate hRows
  exact ⟨hKeep,hNew.2.2.2.2⟩

end PhaseFortyThreeSevenEightTwelveBound
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTwelveBound.seven_eight_following_twelve_bound
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTwelveBound.returning_phase43_seven_eight_twelve
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTwelveBound.returning_phase12_two_second9_seven_eight_twelve
