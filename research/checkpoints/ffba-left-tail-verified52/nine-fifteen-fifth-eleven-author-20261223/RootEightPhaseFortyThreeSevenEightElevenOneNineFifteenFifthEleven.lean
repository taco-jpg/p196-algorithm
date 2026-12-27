import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero

/-! The actual fifth10 arm conflicts with the same phase48 following port.
All full physical parents and complete terminal maps are preserved.
Source-only successor; no native acceptance is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven

private theorem one_one_zero_port_head_positive
    (a r : Nat) (hq : (a+r)/10=0) :
    1≤(a+1)%10+(a+r)%10 := by
  omega

/-- A reverse-one outlet0 makes the low1/high1 aligned word nonempty
with a positive first coefficient. The actual carry is not replaced. -/
theorem aligned_one_one_reverse_zero_head_positive
    (A X : List Nat) (hAr : exitCarry A.reverse 1=0)
    (hXdef : X=aligned A 1 1) :
    X≠[] ∧ 1≤X.headD 0 := by
  have hAne : A≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hAr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨a,U,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have hquot : (a+exitCarry U.reverse 1)/10=0 := by
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry] using hAr
  have hhead := ffba_seven_even_aligned_head A X 1 1 hAne hXdef
  have hpos : 1≤X.headD 0 := by
    have hs := one_one_zero_port_head_positive a (exitCarry U.reverse 1) hquot
    simpa only [hhead,hAword,List.headD_cons,List.tail_cons] using hs
  refine ⟨?_,hpos⟩
  intro hn
  have hbad : (1:Nat)≤0 := by
    simpa only [hn,List.headD_nil] using hpos
  exact (by decide : ¬((1:Nat)≤0)) hbad

/-- The reflected inlet0 after source head9 keeps the complete
terminal4 residual and its variable final pad. -/
theorem phase48_nine_zero_tail_factor
    (X : List Nat) (hXr : exitCarry X.reverse 0=0) :
    onePhase48Tail (9::X)=10::
      List.zipWith (·+·) (digits X 0++[2+exitCarry X 0])
        (9::(digits X.reverse 0).reverse) := by
  have hFr : exitCarry (9::X).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hXr,
      Nat.reduceAdd,Nat.reduceDiv]
  unfold onePhase48Tail
  rw [hFr,ffba_seven_six_zero_reverse_digits_cons 9 X 0]
  simp only [digits,exitCarry,hXr,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- A positive aligned following head, together with its actual outlet0,
forces a nonempty target tail whose first coefficient is at least10. -/
theorem phase48_nine_zero_following_head_lower
    (X R : List Nat) (hXr : exitCarry X.reverse 0=0)
    (hXne : X≠[]) (hXpos : 1≤X.headD 0)
    (h48 : onePhase48Tail (9::X)=R++[4]) :
    R.tail≠[] ∧ 10≤R.tail.headD 0 := by
  have hfactor := phase48_nine_zero_tail_factor X hXr
  have hEq : 10::
      List.zipWith (·+·) (digits X 0++[2+exitCarry X 0])
        (9::(digits X.reverse 0).reverse)=R++[4] :=
    hfactor.symm.trans h48
  have hRne : R≠[] := by
    intro hn
    have hh := congrArg (fun P : List Nat => P.headD 0) hEq
    have hbad : (10:Nat)=4 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hh
    exact (by decide : (10:Nat)≠4) hbad
  obtain ⟨r,A,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hcut : List.zipWith (·+·) (digits X 0++[2+exitCarry X 0])
      (9::(digits X.reverse 0).reverse)=A++[4] :=
    (List.cons.inj (by simpa only [hRword,List.cons_append] using hEq)).2
  have hlen : A.length=X.length := by
    have hh := congrArg List.length hcut
    simp only [List.length_zipWith,List.length_append,List.length_cons,
      List.length_nil,digits_length,List.length_reverse,Nat.min_self,
      Nat.reduceAdd] at hh
    omega
  have hAne : A≠[] := by
    intro hn
    apply hXne
    apply List.length_eq_zero.mp
    simpa only [hn,List.length_nil] using hlen.symm
  have hXhi : X.headD 0≤9 := by
    have hquot : (X.headD 0+exitCarry X.tail.reverse 0)/10=0 :=
      (ffba_seven_even_reverse_head X 0 hXne).symm.trans hXr
    omega
  have hmod : X.headD 0%10=X.headD 0 :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hXhi)
  have hhead : X.headD 0%10+9=A.headD 0 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_padded_head X A 0 0 9 (2+exitCarry X 0) 4
        hXne hAne hcut
  have hAlo : 10≤A.headD 0 := by
    rw [←hhead,hmod]
    exact Nat.add_le_add_right hXpos 9
  exact ⟨by simpa only [hRword,List.tail_cons] using hAne,
    by simpa only [hRword,List.tail_cons] using hAlo⟩

/-- The same phase47 following outlet0 makes the phase48 aligned tail
positive. In the actual fifth10 arm, its complete phase48 map contradicts
the already established reverse-zero outlet of the identical target tail. -/
theorem nine_fifteen_fifth_ten_impossible
    (Q : Nat → List Nat) (hZero : NineFifteenFollowingZeroTrace Q)
    (hTen : (Q 49).tail.tail.tail.tail.headD 0=10) : False := by
  obtain ⟨hLeading,hJoin,h45ne,h45r,h46head,h47head,h48head,hHeadEq⟩ := hZero.1
  obtain ⟨hEarlier,hOpening,hBoundary,M,T,C,J,F,R,
    he44,he45,he46,he47,he48,he49,
    hM,hT,hC,hJ,hF,hR,hM9,hMr,hTne,hRne,
    hCdef,hJdef,hFdef,h48map,hTr,hJr,hRr,hFrBound,
    hRaw,hRows,hT12,h45sixth⟩ := hLeading
  have hJhead : J.headD 0=14 := by
    simpa only [he47,List.tail_cons] using h47head
  have hJtail : exitCarry J.tail.reverse 1=0 := by
    rcases hRows with h0 | h1
    · obtain ⟨ht,hu,hc,hj,hq,hf,he,hr,hz⟩ := h0
      have hbad : (13:Nat)=14 := hj.symm.trans hJhead
      exact False.elim ((by decide : (13:Nat)≠14) hbad)
    · obtain ⟨ht,hu,hc,hj,hq,hf,hr⟩ := h1
      exact hq
  have hJne : J≠[] := by
    intro hn
    have hbad : (0:Nat)=14 := by simpa only [hn,List.headD_nil] using hJhead
    exact (by decide : (0:Nat)≠14) hbad
  obtain ⟨j,A,hJword0⟩ := List.exists_cons_of_ne_nil hJne
  have hj14 : j=14 := by simpa only [hJword0,List.headD_cons] using hJhead
  have hJword : J=14::A := by simpa only [hj14] using hJword0
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hJword,List.tail_cons] using hJtail
  let X := aligned A 1 1
  have hFword : F=9::X := by
    simpa only [hJword,aligned_cons,hAr,X,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hFdef
  have hXpositive := aligned_one_one_reverse_zero_head_positive A X hAr rfl
  have hsum : 10+exitCarry F.reverse 0=10+0 := by
    have hh := hHeadEq.symm.trans hTen
    simpa only [he48,List.tail_cons,Nat.reduceAdd,Nat.add_zero] using hh
  have hFr : exitCarry F.reverse 0=0 := Nat.add_left_cancel hsum
  have hX : bounded X := by
    intro x hx
    exact hF x (by rw [hFword]; exact List.mem_cons_of_mem 9 hx)
  have hXrBound : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hquot : (9+exitCarry X.reverse 0)/10=0 := by
    simpa only [hFword,List.reverse_cons,exit_append,exitCarry] using hFr
  have hXr : exitCarry X.reverse 0=0 :=
    ffba_t9_zero_nine_reverse_zero _ hXrBound hquot
  have h48 : onePhase48Tail (9::X)=R++[4] := by
    simpa only [hFword] using h48map
  have hLower := phase48_nine_zero_following_head_lower X R hXr
    hXpositive.1 hXpositive.2 h48
  have hRtail : exitCarry R.tail.reverse 0=0 := by
    simpa only [he49,List.tail_cons] using hZero.2
  have hbad : (R.tail.headD 0+exitCarry R.tail.tail.reverse 0)/10=0 :=
    (ffba_seven_even_reverse_head R.tail 0 hLower.1).symm.trans hRtail
  exact ffba_t9_following_zero_high_reverse _ _ hLower.2 hbad

abbrev NineFifteenFifthElevenTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenFollowingZeroTrace Q ∧
    (Q 49).tail.tail.tail.tail.headD 0=11

/-- Only the actual fifth11 coefficient survives. The entire following-zero
trace, including both original terminal-map parents, is retained. -/
theorem nine_fifteen_fifth_eleven
    (Q : Nat → List Nat) (hZero : NineFifteenFollowingZeroTrace Q) :
    NineFifteenFifthElevenTrace Q := by
  have hKeep := hZero
  obtain ⟨hLeading,hJoin,h45ne,h45r,h46head,h47head,h48head,hHeadEq⟩ := hZero.1
  obtain ⟨hEarlier,hOpening,hBoundary,M,T,C,J,F,R,
    he44,he45,he46,he47,he48,he49,
    hM,hT,hC,hJ,hF,hR,hM9,hMr,hTne,hRne,
    hCdef,hJdef,hFdef,h48map,hTr,hJr,hRr,hFrBound,
    hRaw,hRows,hT12,h45sixth⟩ := hLeading
  have hEq : (Q 49).tail.tail.tail.tail.headD 0=10+exitCarry F.reverse 0 := by
    simpa only [he48,List.tail_cons] using hHeadEq
  rcases ffba_t9_zero_bit_cases _ hFrBound with h0 | h1
  · have hTen : (Q 49).tail.tail.tail.tail.headD 0=10 := by
      simpa only [h0,Nat.add_zero] using hEq
    exact False.elim (nine_fifteen_fifth_ten_impossible Q hKeep hTen)
  · exact ⟨hKeep,by simpa only [h1,Nat.reduceAdd] using hEq⟩

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_following_zero Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven Q (hKeep.2 h11 hone ht9 h15)

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_following_zero Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven Q (hKeep.2 h11 hone ht9 h15)

#print axioms aligned_one_one_reverse_zero_head_positive
#print axioms phase48_nine_zero_tail_factor
#print axioms phase48_nine_zero_following_head_lower
#print axioms nine_fifteen_fifth_ten_impossible
#print axioms nine_fifteen_fifth_eleven
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven
end PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven
end UniformCapLeftTailDynamics
