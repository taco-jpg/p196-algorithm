import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenSeventeen
import Lean.PrivateName

/-! The SAME actual middle o17 row has a phase44 source9::7::A.
The earlier aligned word is l::13::R, with correlated reverse ports.
This source is uncompiled; no orbit witness or global exclusion is claimed. -/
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

macro "ffba_middle17_phase44_source_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenSeventeen
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeen.phase44_seventeen_source_scalar))

namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining

/-- The preceding extraction requires no following-head14 hypothesis.
Reuse the existing full seven factor and the exact existing source scalar. -/
theorem phase44_nine_seventeen_complete_sources
    (M V : List Nat) (hM : bounded M)
    (hM9 : M.headD 0=9) (hMr : exitCarry M.reverse 0=0)
    (hmap : sevenFollowingResidual M 1=(5::17::V)++[16]) :
    ∃ B : List Nat, M=9::7::B ∧ bounded B ∧
      tenSeventeenPhase44Tail B=V++[16] ∧ B.length=V.length := by
  have hMne : M≠[] := by
    intro hn
    have hh : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hM9
    exact (by decide : (0:Nat)≠9) hh
  obtain ⟨m,A,hMcons⟩ := List.exists_cons_of_ne_nil hMne
  have hm : m=9 := by simpa only [hMcons,List.headD_cons] using hM9
  have hMshape : M=9::A := by simpa only [hm] using hMcons
  have hA : bounded A := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem 9 hx
  have hquotA : (9+exitCarry A.reverse 0)/10=0 := by
    simpa only [hMshape,List.reverse_cons,exit_append,exitCarry] using hMr
  have hAr : exitCarry A.reverse 0=0 :=
    (ffba_six_zero_reverse_nine_lower 9 (exitCarry A.reverse 0) 0
      hquotA (by decide)).2
  have hfactor := ffba_six_phase50_nine_zero_factor A hAr
  have hmap9 : sevenFollowingResidual (9::A) 1=(5::17::V)++[16] := by
    simpa only [hMshape] using hmap
  have hcut : nineZeroFiftyTail A=(17::V)++[16] := by
    calc
      nineZeroFiftyTail A=(twoFiftyResidual (9::A)).tail := by
        simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
      _=(sevenFollowingResidual (9::A) 1).tail := rfl
      _=(17::V)++[16] := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hmap9
  have hAne : A≠[] := by
    intro hn
    have hh : (18:Nat)=17 := by
      simpa only [hn,nineZeroFiftyTail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) hcut
    exact (by decide : (18:Nat)≠17) hh
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAcons]
    exact List.mem_cons_of_mem a hx
  have hBbound : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hquot : (a+exitCarry B.reverse 0)/10=0 := by
    simpa only [hAcons,List.reverse_cons,exit_append,exitCarry] using hAr
  have hhead : (a+1)%10+9=17 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [hAcons,nineZeroFiftyTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons] using hh
  have ha7 := ffba_middle17_phase44_source_scalar a (exitCarry B.reverse 0)
    hBbound hquot hhead
  have hAshape : A=7::B := by simpa only [ha7] using hAcons
  have hcutB : tenSeventeenPhase44Tail B=V++[16] := by
    have hh : nineZeroFiftyTail (7::B)=(17::V)++[16] := by
      simpa only [hAshape] using hcut
    rw [phase44_seven_complete_factor B hB,List.cons_append] at hh
    exact (List.cons.inj hh).2
  have hlen : B.length=V.length := by
    have hh : B.length+1=V.length+1 := by
      simpa [tenSeventeenPhase44Tail,digits_length] using congrArg List.length hcutB
    exact Nat.add_right_cancel hh
  exact ⟨B,by simpa only [hAshape] using hMshape,hB,hcutB,hlen⟩


private theorem aligned_seven_source_scalar (x d r : Nat)
    (hd : d=0 ∨ d=1) (hr : r≤1)
    (hq : (x+r)/10=1)
    (hhead : (x+d)%10+(x+r)%10=7) :
    x=13 ∧ d+r=1 := by
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hd with rfl | rfl <;>
    rcases hrCases with rfl | rfl <;> constructor <;> omega

/-- The SAME aligned word determines both correlated source branches.
The true low inlet is1 after the fixed coefficient13. -/
theorem aligned_nine_seven_sources
    (L M A : List Nat) (hL : bounded L)
    (hHead : L.headD 0=9 ∨ L.headD 0=14)
    (hLf : exitCarry L 0=0)
    (hMword : M=aligned L 0 0) (hMshape : M=9::7::A) :
    ∃ (l : Nat) (R : List Nat),
      L=l::13::R ∧ bounded R ∧ R≠[] ∧
      ((l=9 ∧ exitCarry R.reverse 0=1) ∨
       (l=14 ∧ exitCarry R.reverse 0=0)) ∧
      exitCarry R 1=0 ∧ A=aligned R 1 0 := by
  have hLne : L≠[] := by
    intro hn
    have hh : (0:Nat)=9 ∨ (0:Nat)=14 := by
      simpa only [hn,List.headD_nil] using hHead
    rcases hh with hh | hh <;> omega
  obtain ⟨l,C,hLshape⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=9 ∨ l=14 := by
    simpa only [hLshape,List.headD_cons] using hHead
  have hC : bounded C := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem l hx
  have hc : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hFull : aligned (l::C) 0 0=9::7::A := by
    simpa only [hLshape] using hMword.symm.trans hMshape
  have hHeadEq : l%10+(l+exitCarry C.reverse 0)%10=9 := by
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using
      congrArg (fun X : List Nat => X.headD 0) hFull
  have hC1 : exitCarry C.reverse 0=1 := by
    rcases hl with hl9 | hl14
    · have hh : 9+(9+exitCarry C.reverse 0)%10=9 := by
        simpa only [hl9,Nat.reduceMod] using hHeadEq
      omega
    · have hh : 4+(14+exitCarry C.reverse 0)%10=9 := by
        simpa only [hl14,Nat.reduceMod] using hHeadEq
      omega
  have hCword : aligned C (l/10) 0=7::A := by
    have hh := hFull
    rw [aligned_cons] at hh
    simpa only [Nat.add_zero] using (List.cons.inj hh).2
  have hCne : C≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hC1
    omega
  obtain ⟨x,R,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hR : bounded R := by
    intro y hy
    apply hC y
    rw [hCshape]
    exact List.mem_cons_of_mem x hy
  have hr : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun y hy => hR y (List.mem_reverse.mp hy))
  have hd : l/10=0 ∨ l/10=1 := by
    rcases hl with hl9 | hl14
    · exact Or.inl (by simp only [hl9,Nat.reduceDiv])
    · exact Or.inr (by simp only [hl14,Nat.reduceDiv])
  have hq : (x+exitCarry R.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hC1
  have hHead7 : (x+l/10)%10+(x+exitCarry R.reverse 0)%10=7 := by
    simpa only [hCshape,aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hCword
  have hSelected := aligned_seven_source_scalar x (l/10)
    (exitCarry R.reverse 0) hd hr hq hHead7
  have hx13 : x=13 := hSelected.1
  have hNext : (13+l/10)/10=1 := by
    rcases hd with hd0 | hd1
    · simp only [hd0,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [hd1,Nat.reduceAdd,Nat.reduceDiv]
  have hTailEq : aligned R ((x+l/10)/10) 0=A := by
    have hh : ((x+l/10)%10+(x+exitCarry R.reverse 0)%10)::
        aligned R ((x+l/10)/10) 0=7::A := by
      simpa only [hCshape,aligned_cons] using hCword
    exact (List.cons.inj hh).2
  have hAword : A=aligned R 1 0 := by
    simpa only [hx13,hNext] using hTailEq.symm
  have hCforward : exitCarry C (l/10)=0 := by
    simpa only [hLshape,exitCarry,Nat.add_zero] using hLf
  have hRf : exitCarry R 1=0 := by
    simpa only [hCshape,hx13,exitCarry,hNext] using hCforward
  have hRne : R≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,exitCarry] using hRf
    omega
  have hRows : (l=9 ∧ exitCarry R.reverse 0=1) ∨
      (l=14 ∧ exitCarry R.reverse 0=0) := by
    rcases hl with hl9 | hl14
    · exact Or.inl ⟨hl9,by
        simpa only [hl9,Nat.reduceDiv,Nat.zero_add] using hSelected.2⟩
    · have hh : 1+exitCarry R.reverse 0=1 := by
        simpa only [hl14,Nat.reduceDiv] using hSelected.2
      exact Or.inr ⟨hl14,by omega⟩
  exact ⟨l,R,by simpa only [hCshape,hx13] using hLshape,
    hR,hRne,hRows,hRf,hAword⟩

abbrev MiddleSeventeenPhase44Trace (Q : Nat → List Nat) : Prop :=
  ∃ (l : Nat) (R M A S : List Nat),
    Q 43=6::7::l::13::R ∧ Q 44=12::15::M ∧
    Q 45=8::9::5::17::S ∧
    bounded R ∧ bounded M ∧ bounded A ∧ bounded S ∧ R≠[] ∧
    ((l=9 ∧ exitCarry R.reverse 0=1) ∨
     (l=14 ∧ exitCarry R.reverse 0=0)) ∧
    exitCarry R 1=0 ∧ exitCarry S 1=1 ∧
    M=9::7::A ∧ M=aligned (l::13::R) 0 0 ∧ A=aligned R 1 0 ∧
    sevenFollowingResidual M 1=(5::17::S)++[16] ∧
    tenSeventeenPhase44Tail A=S++[16] ∧
    A.length=R.length ∧ S.length=R.length

/-- The full previous raw producer and complete earlier trace remain.
Each new suffix and carry belongs to the identical Q. -/
theorem eleven_one_middle_seventeen_phase44_sources
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q)
    (ho : (Q 45).tail.tail.tail.headD 0=17) :
    ((ElevenOneMiddleRemainingTrace Q ∧
      ((Q 45).tail.tail.tail.headD 0=17 → MiddleSeventeenActualFifthRows Q)) ∧
      SevenSevenEarlierTrace Q) ∧ MiddleSeventeenPhase44Trace Q := by
  refine ⟨⟨eleven_one_middle_seventeen_sources Q hMiddle,hEarlier⟩,?_⟩
  have hEarlierSources : ElevenOneEarlierSources Q := hMiddle.2.1.1
  have hEight : SevenEightOpeningFacts Q := hEarlierSources.2.2.1
  obtain ⟨hFive,hLheadQ,hM9Q,hMrQ,_⟩ := hEight
  clear hEarlierSources hMiddle
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44,h45,h46,h47,h48,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    hMap44,hMap46,hMap48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  obtain ⟨w,O,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw5 : w=5 := by
    simpa only [h45,hWcons,List.tail_cons,List.headD_cons] using hFive
  have hOhead : O.headD 0=17 := by
    simpa only [h45,hWcons,List.tail_cons] using ho
  have hOne : O≠[] := by
    intro hn
    have hh : (0:Nat)=17 := by simpa only [hn,List.headD_nil] using hOhead
    exact (by decide : (0:Nat)≠17) hh
  obtain ⟨o,S,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho17 : o=17 := by simpa only [hOcons,List.headD_cons] using hOhead
  have hWshape : W=5::17::S := by
    simpa only [hw5,hOcons,ho17] using hWcons
  have hS : bounded S := by
    intro x hx
    apply hW x
    rw [hWshape]
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem 17 hx)
  have hM9 : M.headD 0=9 := by
    simpa only [h44,List.tail_cons] using hM9Q
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44,List.tail_cons] using hMrQ
  have hLhead : L.headD 0=9 ∨ L.headD 0=14 := by
    simpa only [h43,List.tail_cons] using hLheadQ
  have hFull44 : sevenFollowingResidual M 1=(5::17::S)++[16] := by
    simpa only [hWshape] using hMap44
  obtain ⟨A,hMshape,hA,hCut44,hAS⟩ :=
    phase44_nine_seventeen_complete_sources M S hM hM9 hMr hFull44
  obtain ⟨l,R,hLshape,hR,hRne,hRows,hRf,hAword⟩ :=
    aligned_nine_seven_sources L M A hL hLhead hLf hMdef hMshape
  have hSf : exitCarry S 1=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hAR : A.length=R.length := by
    have hh : A.length+2=R.length+2 := by
      simpa only [hMshape,hLshape,List.length_cons,Nat.add_assoc] using hML
    exact Nat.add_right_cancel hh
  have hSR : S.length=R.length := hAS.symm.trans hAR
  have hMfull : M=aligned (l::13::R) 0 0 := by
    simpa only [hLshape] using hMdef
  exact ⟨l,R,M,A,S,by simpa only [hLshape] using h43,h44,
    by simpa only [hWshape] using h45,hR,hM,hA,hS,hRne,hRows,
    hRf,hSf,hMshape,hMfull,hAword,hFull44,hCut44,hAR,hSR⟩

theorem returning_phase43_seven_eight_eleven_one_middle_seventeen_phase44
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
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
      MiddleSeventeenPhase44Trace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_seventeen_sources Q h hsix hp hk7 h8
  have hOpen := returning_phase43_seven_eight_opening_five Q h hsix hp hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hMiddle : ElevenOneMiddleActualTrace Q := (hKeep.1.2 h11 hone hTargets).1.1
  exact (eleven_one_middle_seventeen_phase44_sources Q hMiddle hEarlier ho).2

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase44
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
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
      MiddleSeventeenPhase44Trace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_sources Q h P hrow12 h9 hk7 h8
  have hOpen := returning_phase12_two_second9_seven_eight_opening_five Q h P hrow12 h9 hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hMiddle : ElevenOneMiddleActualTrace Q := (hKeep.1.2 h11 hone hTargets).1.1
  exact (eleven_one_middle_seventeen_phase44_sources Q hMiddle hEarlier ho).2

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour.phase44_nine_seventeen_complete_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour.aligned_nine_seven_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour.eleven_one_middle_seventeen_phase44_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour.returning_phase43_seven_eight_eleven_one_middle_seventeen_phase44
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour.returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_phase44
