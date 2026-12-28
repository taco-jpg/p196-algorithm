import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing

/-! The actual o13/t14 row has incompatible bounds on the identical
phase45 suffix. All previous physical conclusions remain literal.
The complete phase44/46 maps and their nil borders are retained.
This source is uncompiled and has no native acceptance claim. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing

macro "ffba_middle_thirteen_small_pad_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightOpeningSources.phase44_small_pad_bound))

private theorem phase44_four_source_heads (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : a%10+3+(a+r)/10=4) : a=1 ∨ a=10 := by
  have haCases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h ⊢ <;>
    (first | decide | omega)

private theorem phase46_ten_aligned_source_lower
    (p r c w j e : Nat) (hr : r≤1) (hw : w≤1) (he : e≤1)
    (hp : (p+r)/10=1) (hc : c=p%10+(p+r)%10)
    (hj : j=(c+1)%10+(c+w)/10) (hjq : (j+e)/10=1) :
    14≤p := by
  have hp9 : 9≤p := by omega
  by_cases hp14 : 14≤p
  · exact hp14
  · have hp13 : p≤13 := by omega
    by_cases hpEq : p=9
    · have hr1 : r=1 := by omega
      have hc9 : c=9 := by omega
      have hj1 : j≤1 := by omega
      omega
    · have hp10 : 10≤p := by omega
      have hc7 : c≤7 := by
        have hpCases : p=10 ∨ p=11 ∨ p=12 ∨ p=13 := by omega
        have hrCases : r=0 ∨ r=1 := by omega
        rcases hpCases with rfl | rfl | rfl | rfl <;>
          rcases hrCases with rfl | rfl <;>
          simp only [Nat.reduceAdd,Nat.reduceMod] at hc <;> omega
      have hzero : (c+w)/10=0 := by omega
      have hj8 : j≤8 := by omega
      omega

/-- The entire phase44 target is used, including the singleton-source
boundary. The small-pad estimate is reused from the old generic proof. -/
theorem thirteen_phase44_four_following_upper
    (A P : List Nat) (hA : bounded A) (hPne : P≠[])
    (hmap : thirteenPhase44Tail A=(4::P)++[16]) :
    P.headD 0≤11 := by
  have hAne : A≠[] := by
    intro hnil
    have hh : (11:Nat)=4 := by
      simpa only [hnil,thirteenPhase44Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd] using
        congrArg (fun X : List Nat => X.headD 0) hmap
    exact (by decide : (11:Nat)≠4) hh
  obtain ⟨a,B,hAB⟩ := List.exists_cons_of_ne_nil hAne
  have ha18 : a≤18 := hA a (by rw [hAB]; exact List.mem_cons_self)
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAB]
    exact List.mem_cons_of_mem a hx
  have hr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hhead : a%10+3+(a+exitCarry B.reverse 0)/10=4 := by
    simpa only [hAB,thirteenPhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
        congrArg (fun X : List Nat => X.headD 0) hmap
  have ha := phase44_four_source_heads a (exitCarry B.reverse 0) ha18 hr hhead
  obtain ⟨p,V,hPV⟩ := List.exists_cons_of_ne_nil hPne
  have hBne : B≠[] := by
    intro hnil
    have hh : ([] : List Nat)=V++[16] := by
      simpa only [hAB,hnil,hPV,thirteenPhase44Tail,digits,exitCarry,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons,List.tail_nil] using
          congrArg (fun X : List Nat => X.tail.tail) hmap
    have hz : (0:Nat)=V.length+1 := by
      simpa only [List.length_nil,List.length_append,List.length_cons,Nat.zero_add] using
        congrArg List.length hh
    exact Nat.succ_ne_zero V.length hz.symm
  obtain ⟨b,C,hBC⟩ := List.exists_cons_of_ne_nil hBne
  have hfull := hmap
  rw [hAB] at hfull
  unfold thirteenPhase44Tail at hfull
  rw [ffba_seven_eight_reverse_digits_cons a B 0] at hfull
  have hPhead : P.headD 0=(B.headD 0+a/10)%10+
      (a+exitCarry B.reverse 0)%10 := by
    simpa only [hBC,hPV,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.add_zero] using
        (congrArg (fun X : List Nat => X.tail.headD 0) hfull).symm
  have hquot : a/10=(a+1)/10 := by
    rcases ha with rfl | rfl <;> decide
  apply ffba_middle_thirteen_small_pad_bound a (B.headD 0)
    (exitCarry B.reverse 0) (P.headD 0) ha hr
  simpa only [hquot] using hPhead

/-- This lower bound uses the identical P, C and J. The complete ten
residual is the existing phase46 residual, with both source inlets1. -/
theorem ten_phase46_aligned_source_lower
    (P C J : List Nat) (hP : bounded P) (hC : bounded C) (hJ : bounded J)
    (hPne : P≠[]) (hPr : exitCarry P.reverse 1=1)
    (hCword : C=aligned P 0 1) (hJmap : J=tenPhase46Tail C)
    (hJr : exitCarry J.reverse 1=1) :
    14≤P.headD 0 := by
  have hCne : C≠[] := by
    intro hnil
    obtain ⟨p,R,hPR⟩ := List.exists_cons_of_ne_nil hPne
    have hh : ([] : List Nat)=aligned P 0 1 := hnil.symm.trans hCword
    rw [hPR,aligned_cons] at hh
    cases hh
  have hJne : J≠[] := by
    intro hnil
    obtain ⟨c,D,hCD⟩ := List.exists_cons_of_ne_nil hCne
    have hh : ([] : List Nat)=tenPhase46Tail C := hnil.symm.trans hJmap
    simp only [hCD,tenPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons] at hh
    cases hh
  have hr := ffba_seven_even_tail_bound P 1 hP (by decide)
  have hw := ffba_seven_even_tail_bound C 1 hC (by decide)
  have he := ffba_seven_even_tail_bound J 1 hJ (by decide)
  have hp : (P.headD 0+exitCarry P.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head P 1 hPne).symm.trans hPr
  have hc : C.headD 0=P.headD 0%10+
      (P.headD 0+exitCarry P.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      (ffba_seven_even_aligned_head P C 0 1 hPne hCword)
  have hCq := ffba_seven_even_reverse_head C 1 hCne
  have hJhead : J.headD 0=(C.headD 0+1)%10+exitCarry C.reverse 1 := by
    obtain ⟨c,D,hCD⟩ := List.exists_cons_of_ne_nil hCne
    simpa only [hCD,tenPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) hJmap
  have hj : J.headD 0=(C.headD 0+1)%10+
      (C.headD 0+exitCarry C.tail.reverse 1)/10 := by
    simpa only [hCq] using hJhead
  have hjq : (J.headD 0+exitCarry J.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head J 1 hJne).symm.trans hJr
  exact phase46_ten_aligned_source_lower (P.headD 0)
    (exitCarry P.tail.reverse 1) (C.headD 0) (exitCarry C.tail.reverse 1)
    (J.headD 0) (exitCarry J.tail.reverse 1) hr hw he hp hc hj hjq

/-- The two bounds concern the identical P selected by the complete
phase44 and phase46 cuts, including the actual alignment C=aligned P0 1. -/
theorem middle_thirteen_fourteen_trace_impossible
    (Q : Nat → List Nat) (hTrace : MiddleThirteenFollowingTrace Q)
    (htarget : (Q 49).tail.tail.tail.headD 0=14) : False := by
  obtain ⟨t,M,A44,S,B,L,U,T,h44,h45,h46,h47,h48,h49,
    hM,hA44,hS,hB,hL,hU,hT,hSne,hBne,hLne,hUne,hTne,
    hSr,hLr,hUr,hSf,hLf,hTf,hBword,hUword,hMshape,
    hFull44,h44res,hLmap,hMapEleven,hMapFull46,hCut48,hFull48,
    hUlength,hRows⟩ := hTrace
  have ht : t=14 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using htarget
  have hSelected : S.headD 0=4 ∧ exitCarry S.tail.reverse 1=1 ∧
      B.headD 0=10 ∧ L.headD 0=7 ∧ exitCarry L.tail.reverse 1=1 := by
    rcases hRows with h14 | h15
    · exact ⟨h14.2.1,h14.2.2.1,h14.2.2.2.1,
        h14.2.2.2.2.1,h14.2.2.2.2.2.1⟩
    · exact False.elim ((by decide : (14:Nat)≠15) (ht.symm.trans h15.1))
  obtain ⟨s,P,hScons⟩ := List.exists_cons_of_ne_nil hSne
  have hs4 : s=4 := by simpa only [hScons,List.headD_cons] using hSelected.1
  have hSshape : S=4::P := by simpa only [hs4] using hScons
  have hP : bounded P := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem 4 hx
  have hPr : exitCarry P.reverse 1=1 := by
    simpa only [hSshape,List.tail_cons] using hSelected.2.1
  have hPf : exitCarry P 0=1 := by
    simpa only [hSshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
  have hPne : P≠[] := by
    intro hnil
    have hh : (0:Nat)=1 := by simpa only [hnil,exitCarry] using hPf
    exact (by decide : (0:Nat)≠1) hh
  obtain ⟨b,C,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  have hb10 : b=10 := by simpa only [hBcons,List.headD_cons] using hSelected.2.2.1
  have hBshape : B=10::C := by simpa only [hb10] using hBcons
  have hC : bounded C := by
    intro x hx
    apply hB x
    rw [hBshape]
    exact List.mem_cons_of_mem 10 hx
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl7 : l=7 := by simpa only [hLcons,List.headD_cons] using hSelected.2.2.2.1
  have hLshape : L=7::J := by simpa only [hl7] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem 7 hx
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hLshape,List.tail_cons] using hSelected.2.2.2.2
  have hCword : C=aligned P 0 1 := by
    have hh : 10::C=10::aligned P 0 1 := by
      simpa only [hBshape,hSshape,aligned_cons,hPr,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hBword
    exact (List.cons.inj hh).2
  have hTail : J=(sixPhase46Tail (10::C)).tail := by
    simpa only [hLshape,hBshape,List.tail_cons] using congrArg List.tail hLmap
  have hJmap : J=tenPhase46Tail C := by
    calc
      J=(sixPhase46Tail (10::C)).tail := hTail
      _=(elevenPhase46Tail (10::C)).tail := rfl
      _=tenPhase46Tail C := by
        simpa only [List.tail_cons] using
          congrArg List.tail (phase46_ten_complete_factor C hC)
  have hCut44 : thirteenPhase44Tail A44=(4::P)++[16] := by
    simpa only [hSshape] using h44res
  have hUpper := thirteen_phase44_four_following_upper A44 P hA44 hPne hCut44
  have hLower := ten_phase46_aligned_source_lower P C J
    hP hC hJ hPne hPr hCword hJmap hJr
  exact (by decide : ¬ ((14:Nat)≤11)) (Nat.le_trans hLower hUpper)

/-- The entire prior raw producer is retained; only its target14 arm
is removed. This does not assert a realization or exclude target15. -/
theorem middle_thirteen_target_fifteen
    (Q : Nat → List Nat)
    (hKeep : (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
      MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) :
    ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
      MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
      (Q 49).tail.tail.tail.headD 0=15 := by
  rcases hKeep.2.2 with h14 | h15
  · exact False.elim (middle_thirteen_fourteen_trace_impossible Q hKeep.2.1 h14.1)
  · exact ⟨hKeep,h15.1⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_fifteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_following Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact middle_thirteen_target_fifteen Q (hKeep.2 h11 hone hTargets ho)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_fifteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_following Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact middle_thirteen_target_fifteen Q (hKeep.2 h11 hone hTargets ho)

#print axioms thirteen_phase44_four_following_upper
#print axioms ten_phase46_aligned_source_lower
#print axioms middle_thirteen_fourteen_trace_impossible
#print axioms middle_thirteen_target_fifteen
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_fifteen
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_fifteen
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
end UniformCapLeftTailDynamics
