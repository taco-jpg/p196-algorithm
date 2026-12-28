import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateThirteen

/-! Compose the two complete producers on the identical actual Q53 suffix.
The upper10 bound restricts the earlier actual suffix carries. Both whole
raw producers and both physical parents remain; no realization or branch
exclusion is asserted. This source is uncompiled. -/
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

namespace PhaseFortyThreeSevenEightElevenOneThirteen

abbrev ElevenOneRawSources (Q : Nat → List Nat) : Prop :=
  SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13

abbrev ElevenOneEarlierSources (Q : Nat → List Nat) : Prop :=
  SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q

abbrev ThirteenRawSources (Q : Nat → List Nat) : Prop :=
  (ThreeSixtySourceTrace Q ∧ FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
    ThirteenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    ((Q 53).tail.tail.tail.headD 0≤13 → (Q 53).tail.tail.tail.headD 0≤10)

abbrev ElevenOneThirteenFacts (Q : Nat → List Nat) : Prop :=
  (Q 53).tail.tail.tail.headD 0≤10 ∧
    (Q 51).tail.tail.tail.headD 0≤7 ∧
    ((Q 49).tail.tail.tail.headD 0=9 ∨
     (Q 49).tail.tail.tail.headD 0=10 ∨
     (Q 49).tail.tail.tail.headD 0=11 ∨
     (Q 49).tail.tail.tail.headD 0=14 ∨
     (Q 49).tail.tail.tail.headD 0=15 ∨
     (Q 49).tail.tail.tail.headD 0=16)

abbrev ElevenOneThirteenJoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneRawSources Q ∧ ElevenOneEarlierSources Q ∧
    ThirteenRawSources Q ∧ ElevenOneThirteenFacts Q

/-- The small following cell cuts down the actual earlier source cell.
This is isolated Nat arithmetic, with no list or physical context. -/
theorem eleven_one_small_following_scalar
    (t c b d a q g k v : Nat)
    (ht : t≤18) (hc : c≤1) (hd : d≤1) (hq : q≤1) (hk : k≤1)
    (htr : (t+c)/10=1)
    (hb : b=(t+1)%10+(t+c)%10)
    (ha : a=b%10+3+(b+d)/10)
    (har : (a+q)/10=0)
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+3+(g+k)/10) (hv10 : v≤10) :
    a≤7 ∧ (t=9 ∨ t=10 ∨ t=11 ∨ t=14 ∨ t=15 ∨ t=16) := by
  have ha7 : a≤7 := by
    clear ht hc hd htr hb ha
    have ha9 : a≤9 := by omega
    by_cases hlo : a≤7
    · exact hlo
    have hcases : a=8 ∨ a=9 := by omega
    rcases hcases with h8 | h9
    · have hg17 : g=17+q := by omega
      have hquot : (g+k)/10=1 := by omega
      have hmod : g%10=g-10 := by omega
      omega
    · have hq0 : q=0 := by omega
      have hg9 : g=9 := by omega
      omega
  refine ⟨ha7,?_⟩
  clear hq hk har hg hv hv10
  have ht9 : 9≤t := by omega
  by_cases heq9 : t=9
  · exact Or.inl heq9
  have ht10 : 10≤t := by omega
  have htm : (t+1)%10=t+1-10 := by omega
  have htcm : (t+c)%10=t+c-10 := by omega
  have hblinear : b+20=2*t+1+c := by omega
  have hb18 : b≤18 := by omega
  refine Or.inr ?_
  by_cases hblo : b<10
  · have hbm : b%10=b := by omega
    have ht11 : t≤11 := by omega
    omega
  · have hbd : (b+d)/10=1 := by omega
    have hbm : b%10=b-10 := by omega
    have hab : a+6=b := by omega
    omega

/-- All scalar carries are the actual suffix carries of the retained
T/B/A/G words. The complete phase50/52 terminal maps remain in hOne. -/
theorem eleven_one_trace_small_source
    (Q : Nat → List Nat) (hOne : SevenEightElevenOneFollowingTrace Q)
    (hv10 : (Q 53).tail.tail.tail.headD 0≤10) :
    SevenEightElevenOneFollowingTrace Q ∧
      (Q 51).tail.tail.tail.headD 0≤7 ∧
      ((Q 49).tail.tail.tail.headD 0=9 ∨
       (Q 49).tail.tail.tail.headD 0=10 ∨
       (Q 49).tail.tail.tail.headD 0=11 ∨
       (Q 49).tail.tail.tail.headD 0=14 ∨
       (Q 49).tail.tail.tail.headD 0=15 ∨
       (Q 49).tail.tail.tail.headD 0=16) := by
  have hKeep := hOne
  obtain ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
    hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
    hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,
    ht9,ht17,ht13,htdiv,hb,htbRows,hAlo,hAhi,hBRows,
    hGhead,hVhead,hVlo,hVhi,hV13,hVf,
    hAB,hGA,hVG,hDE,hCut50actual,hTail50,hCut52actual,hTail52⟩ := hOne
  have ht : t≤18 := Nat.le_trans ht17 (by decide)
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hd := ffba_seven_even_tail_bound B 0 hB (by decide)
  have hq := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hk := ffba_seven_even_tail_bound G 1 hG (by decide)
  have htr : (t+exitCarry E.reverse 0)/10=1 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hBr : exitCarry B.reverse 0=(b+exitCarry B.tail.reverse 0)/10 := by
    have hh := ffba_seven_even_reverse_head B 0 hBne
    simpa only [hBshape,List.headD_cons] using hh
  have hAfirst := ffba_seven_even_padded_head B A 0 0
    (3+exitCarry B.reverse 0) (8+exitCarry B 0) 16 hBne hAne hTail50
  have ha : A.headD 0=b%10+3+(b+exitCarry B.tail.reverse 0)/10 := by
    rw [hBr] at hAfirst
    simpa only [hBshape,List.headD_cons,Nat.add_zero,Nat.add_assoc]
      using hAfirst.symm
  have har : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr
  have hGrev := ffba_seven_even_reverse_head G 1 hGne
  have hv : V.headD 0=G.headD 0%10+3+
      (G.headD 0+exitCarry G.tail.reverse 1)/10 := by
    simpa only [hGrev] using hVhead
  have hV10 : V.headD 0≤10 := by
    simpa only [hQ53,List.tail_cons] using hv10
  have hsmall := eleven_one_small_following_scalar t (exitCarry E.reverse 0) b
    (exitCarry B.tail.reverse 0) (A.headD 0) (exitCarry A.tail.reverse 1)
    (G.headD 0) (exitCarry G.tail.reverse 1) (V.headD 0)
    ht hc hd hq hk htr hb ha har hGhead hv hV10
  exact ⟨hKeep,
    by simpa only [hQ51,List.tail_cons] using hsmall.1,
    by simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using hsmall.2⟩

/-- The whole Q53 word identifies the same following suffix before
applying the generic head13 result. Every raw producer is retained. -/
theorem eleven_one_same_q53_thirteen_join
    (Q : Nat → List Nat) (hRaw : ElevenOneRawSources Q)
    (hEarlier : ElevenOneEarlierSources Q)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hRows : FiftySixSixtyHeadRows Q) :
    ElevenOneThirteenJoinedTrace Q := by
  have hOne : SevenEightElevenOneFollowingTrace Q := hRaw.2.2.1
  have hHeads : (Q 53).tail.headD 0=5 ∧ (Q 53).tail.tail.headD 0=13 := by
    obtain ⟨t,b,T,E,B,D,A,G,V,h49,h50,h51,h52,h53,_⟩ := hOne
    exact ⟨by simp only [h53,List.tail_cons,List.headD_cons],
      by simp only [h53,List.tail_cons,List.headD_cons]⟩
  have hLate := three_sixty_head_thirteen_sources Q hSixty hUniform hRows
    hHeads.1 hHeads.2
  have hv10 : (Q 53).tail.tail.tail.headD 0≤10 :=
    hLate.2.2.2 hRaw.2.2.2.2.2.2.2
  have hsmall := eleven_one_trace_small_source Q hOne hv10
  exact ⟨hRaw,hEarlier,hLate,hv10,hsmall.2⟩

theorem returning_phase43_seven_eight_eleven_one_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      ElevenOneThirteenJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_following Q h hsix hp hk7 h8
  have hPrior := hKeep.1
  have hLeadingParent := hPrior.1.1.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hRefined : SevenSevenSixtyRefined Q := hOpeningParent.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hUniformParents := hOpeningParent.1.1.2
  have hUniform : FiftySixSixtyTrace Q := hUniformParents.2.1
  have hRows : FiftySixSixtyHeadRows Q := hUniformParents.2.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hone
  have hBoth := hKeep.2 h11 hone
  exact eleven_one_same_q53_thirteen_join Q hBoth.1 hBoth.2 hSixty hUniform hRows

theorem returning_phase12_two_second9_seven_eight_eleven_one_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      ElevenOneThirteenJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_following Q h P hrow12 h9 hk7 h8
  have hPrior := hKeep.1
  have hLeadingParent := hPrior.1.1.1.1.1.1
  have hOpeningParent := hLeadingParent.1.1
  have hRefined : SevenSevenSixtyRefined Q := hOpeningParent.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hUniformParents := hOpeningParent.1.1.2
  have hUniform : FiftySixSixtyTrace Q := hUniformParents.2.1
  have hRows : FiftySixSixtyHeadRows Q := hUniformParents.2.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hone
  have hBoth := hKeep.2 h11 hone
  exact eleven_one_same_q53_thirteen_join Q hBoth.1 hBoth.2 hSixty hUniform hRows

end PhaseFortyThreeSevenEightElevenOneThirteen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneThirteen.eleven_one_small_following_scalar
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneThirteen.eleven_one_trace_small_source
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneThirteen.eleven_one_same_q53_thirteen_join
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneThirteen.returning_phase43_seven_eight_eleven_one_thirteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneThirteen.returning_phase12_two_second9_seven_eight_eleven_one_thirteen
