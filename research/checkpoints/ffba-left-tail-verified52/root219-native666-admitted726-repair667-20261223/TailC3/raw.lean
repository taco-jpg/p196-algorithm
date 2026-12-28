import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourFiveNineNineSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenNineFollowingUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
import Lean.PrivateName

/-! The low actual next6/c3 row is incompatible with the same phase30
and phase32 words. No independent suffix is substituted for the original
source: the complete alignment and terminal16 survive the inverse peels.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseThirtyTwoSeventeenNineFollowingUpper PhaseThirtySixPrefixBounds
open PhaseThirtyOneFourFiveNineNineSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c3_32_normal_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources.normal_source_state_choices))
macro "c3_32_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))
macro "c3_32_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))
macro "c3_32_eight_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.aligned_eight_reverse_zero_inverse))
macro "c3_32_seventeen_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources.aligned_seventeen_zero))
macro "c3_32_one_low" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSevenSources.aligned_one_ten_zero))
macro "c3_32_one_high" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSevenSources.aligned_one_ten_high))

namespace PhaseThirtyThirtyTwoLowThreeExclusion

theorem phase32_seventeen_aligned_opening
    (R A K : List Nat) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0)
    (hAword : A=aligned R 0 0)
    (hMap : phase32AfterSecond A 18 1=(17::K)++[16]) :
    A=aligned R 0 0 ∧ phase32AfterSecond A 18 1=(17::K)++[16] ∧
      ∃ d g S L, R=d::S ∧ A=g::L ∧ bounded S ∧ bounded L ∧
        L=aligned S 0 0 ∧
        ((d=4 ∧ g=8 ∧ exitCarry S.reverse 0=0) ∨
         (d=8 ∧ g=17 ∧ exitCarry S.reverse 0=1)) ∧
        phase32AfterSecond L g (g/10)=K++[16] ∧
        (g+exitCarry L.reverse 0)%10+g/10=8+exitCarry L.reverse 0 := by
  have hrA : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hState : (18+exitCarry A.reverse 0)%10+1=
      9+exitCarry A.reverse 0 := by
    have hrCases : exitCarry A.reverse 0=0 ∨ exitCarry A.reverse 0=1 := by omega
    rcases hrCases with hport | hport <;>
      simp only [hport,Nat.reduceAdd,Nat.reduceMod]
  obtain ⟨hMapSaved,g,L,hAshape,hL,hg,hi,hCut,hNext⟩ :=
    phase32_normal_complete_step A K 18 1 9 17 hA (by decide)
      hState (by decide) (by decide) hMap
  have hrL : exitCarry L.reverse 0≤1 :=
    exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
  have hEight := c3_32_normal_choices g 1 (exitCarry L.reverse 0) 8
    hg (by decide) hrL (Or.inr (Or.inr rfl)) hNext
  have hAlign : aligned R 0 0=g::L := hAword.symm.trans hAshape
  obtain ⟨d,S,hRshape,hd,hS,hrS,hPort,hHead,hRest⟩ :=
    aligned_zero_cons_inverse R L g 0 hR hRr hAlign
  refine ⟨hAword,hMap,?_⟩
  rcases hEight.1 with hg8 | hg17
  · have hFixed := c3_32_eight_zero d (exitCarry S.reverse 0)
      hrS hPort (by simpa only [hg8] using hHead)
    refine ⟨4,8,S,L,?_,?_,hS,hL,?_,
      Or.inl ⟨rfl,rfl,hFixed.2⟩,?_,?_⟩
    · simpa only [hFixed.1] using hRshape
    · simpa only [hg8] using hAshape
    · simpa only [hFixed.1,Nat.reduceDiv] using hRest.symm
    · simpa only [hg8,Nat.reduceAdd,Nat.reduceDiv] using hCut
    · simpa only [hg8,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using hNext
  · have hFixed := c3_32_seventeen_zero d (exitCarry S.reverse 0)
      hrS hPort (by simpa only [hg17] using hHead)
    refine ⟨8,17,S,L,?_,?_,hS,hL,?_,
      Or.inr ⟨rfl,rfl,hFixed.2⟩,?_,?_⟩
    · simpa only [hFixed.1] using hRshape
    · simpa only [hg17] using hAshape
    · simpa only [hFixed.1,Nat.reduceDiv] using hRest.symm
    · simpa only [hg17,Nat.reduceAdd,Nat.reduceDiv] using hCut
    · simpa only [hg17,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using hNext

private theorem phase32_state_one_eleven_source
    (A B : List Nat) (u i : Nat) (hA : bounded A) (hi : i≤1)
    (hState : (u+exitCarry A.reverse 0)%10+i=1+exitCarry A.reverse 0)
    (hMap : phase32AfterSecond A u i=(11::B)++[16]) :
    ∃ V, A=9::V ∧ bounded V ∧ i=0 ∧ exitCarry V.reverse 0=1 ∧
      phase32AfterSecond V 9 0=B++[16] := by
  cases A with
  | nil =>
    have hBad : ([] : List Nat)=B++[16] := by
      simpa only [phase32AfterSecond,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen := congrArg List.length hBad
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    omega
  | cons a V =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hV : bounded V := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry V.reverse 0≤1 :=
      exit_bound V.reverse 0 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
    have hState' : (u+(a+exitCarry V.reverse 0)/10)%10+i=
        1+(a+exitCarry V.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hHead : (a+i)%10+(u+(a+exitCarry V.reverse 0)/10)%10=11 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hMap
    have hFixed := c3_32_excess_cell a i (exitCarry V.reverse 0)
      ((u+(a+exitCarry V.reverse 0)/10)%10) 1 ha hi hr hState'
      (by simpa only [Nat.reduceAdd] using hHead)
    have hCut : phase32AfterSecond V a ((a+i)/10)=B++[16] := by
      have hh := hMap
      rw [phase32_after_second_cons] at hh
      exact (List.cons.inj hh).2
    exact ⟨V,by simp only [hFixed.1],hV,hFixed.2.1,hFixed.2.2,
      by simpa only [hFixed.1,hFixed.2.1,Nat.reduceAdd,Nat.reduceDiv] using hCut⟩

theorem phase32_seventeen_nine_eleven_prefix_sources
    (R A B : List Nat) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0) (hAword : A=aligned R 0 0)
    (hMap : phase32AfterSecond A 18 1=(17::9::11::B)++[16]) :
    A=aligned R 0 0 ∧ phase32AfterSecond A 18 1=(17::9::11::B)++[16] ∧
      ∃ P, bounded P ∧
        ((R=4::0::P ∧ exitCarry P.reverse 0=1) ∨
         (R=8::10::14::P ∧ exitCarry P.reverse 0=0)) := by
  obtain ⟨hAkeep,hMapKeep,d,g,S,L,hRshape,hAshape,hS,hL,hLword,
    hRows,hCut1,hState1⟩ :=
    phase32_seventeen_aligned_opening R A (9::11::B) hR hA hRr hAword hMap
  have hi1 : g/10≤1 := by
    rcases hRows with h4 | h8
    · simpa only [h4.2.1] using (by decide : (8/10:Nat)≤1)
    · simpa only [h8.2.1] using (by decide : (17/10:Nat)≤1)
  obtain ⟨hCut1Saved,b,M,hLshape,hM,hb,hi2,hCut2,hState2⟩ :=
    phase32_normal_complete_step L (11::B) g (g/10) 8 9
      hL hi1 hState1 (by decide) (by decide) hCut1
  have hrM : exitCarry M.reverse 0≤1 :=
    exit_bound M.reverse 0 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
  have hOne := c3_32_odd_choices b (g/10) (exitCarry M.reverse 0) 1
    hb hi1 hrM (Or.inl rfl) hState2
  have hMapM : phase32AfterSecond M b (b/10)=(11::B)++[16] := by
    simpa only [hOne.2] using hCut2
  have hStateM : (b+exitCarry M.reverse 0)%10+b/10=1+exitCarry M.reverse 0 := by
    simpa only [hOne.2,Nat.reduceSub] using hState2
  have hiM : b/10≤1 := by simpa only [hOne.2] using hi2
  obtain ⟨V,hMshape,hV,hLow,hVr,hCutV⟩ :=
    phase32_state_one_eleven_source M B b (b/10) hM hiM hStateM hMapM
  have hb1 : b=1 := by
    rcases hOne.1 with hb1 | hb10
    · exact hb1
    · have hbad : (1:Nat)=0 := by simpa only [hb10,Nat.reduceDiv] using hLow
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
  have hAlign : aligned S 0 0=1::9::V := by
    simpa only [hb1,hMshape] using hLword.symm.trans hLshape
  refine ⟨hAkeep,hMapKeep,?_⟩
  rcases hRows with ⟨hd4,hg8,hSr0⟩ | ⟨hd8,hg17,hSr1⟩
  · obtain ⟨a,T,hSword,ha,hT,hrT,hPort,hHead,hRest⟩ :=
      aligned_zero_cons_inverse S (9::V) 1 0 hS hSr0 hAlign
    have hFixed := c3_32_one_low a (exitCarry T.reverse 0) 1
      hrT hPort hHead (Or.inl rfl)
    rcases hFixed with ⟨ha0,hr1,hb⟩ | ⟨ha5,hr0,hbad⟩
    · exact ⟨T,hT,Or.inl ⟨
        by simpa only [hd4,hSword,ha0] using hRshape,hr1⟩⟩
    · exact False.elim ((by decide : (1:Nat)≠10) hbad)
  · obtain ⟨a,T,hSword,ha,hT,hrT,hPort,hHead,hRest⟩ :=
      aligned_zero_cons_inverse S (9::V) 1 1 hS hSr1 hAlign
    have hFixed := c3_32_one_high a (exitCarry T.reverse 0) 1
      ha hrT hPort hHead (Or.inl rfl)
    rcases hFixed with ⟨ha10,hr1,hb⟩ | ⟨ha15,hr0,hbad⟩
    · have hNineMap : aligned T 1 0=9::V := by
        simpa only [ha10,Nat.reduceDiv] using hRest
      have hNine := four_five31_nine_matching T V 1 hT
        (by decide) hr1 hNineMap
      rcases hNine with ⟨hbad,hrest⟩ | ⟨hone,P,hTword,hP,hPr,hVword⟩
      · exact False.elim ((by decide : (1:Nat)≠0) hbad)
      · exact ⟨P,hP,Or.inr ⟨
          by simpa only [hd8,hSword,ha10,hTword] using hRshape,hPr⟩⟩
    · exact False.elim ((by decide : (1:Nat)≠10) hbad)

theorem phase30_six_four_five_nine_nine_cut
    (D R : List Nat) (hD : bounded D) (hRne : R≠[])
    (hMap : phase30Prefix D=6::4::5::9::9::R) :
    phase30Prefix D=6::4::5::9::9::R ∧
      ∃ V i p, bounded V ∧ i≤1 ∧ R=phase36Scan V i p ∧
        p+i=1+exitCarry V.reverse 0 := by
  have hScan : phase36Scan D 1 (5+exitCarry D.reverse 0)=6::4::5::9::9::R := by
    simpa only [phase30Prefix,phase36Scan] using hMap
  obtain ⟨a0,V0,hWord0,hBound0,hi0,hCut0,hState0⟩ :=
    prefix36_normal_step D (4::5::9::9::R) 1 (5+exitCarry D.reverse 0)
      6 6 hD (by decide) (List.cons_ne_nil 4 (5::9::9::R))
      (by simpa only [Nat.reduceAdd] using Nat.add_right_comm 5 (exitCarry D.reverse 0) 1) (by decide) (by decide) hScan
  obtain ⟨a1,V1,hWord1,hBound1,hi1,hCut1,hState1⟩ :=
    prefix36_normal_step V0 (5::9::9::R) ((a0+1)/10) ((a0+exitCarry V0.reverse 0)%10)
      0 4 hBound0 hi0 (List.cons_ne_nil 5 (9::9::R))
      hState0 (by decide) (by decide) hCut0.symm
  obtain ⟨a2,V2,hWord2,hBound2,hi2,hCut2,hState2⟩ :=
    prefix36_normal_step V1 (9::9::R) ((a1+((a0+1)/10))/10) ((a1+exitCarry V1.reverse 0)%10)
      4 5 hBound1 hi1 (List.cons_ne_nil 9 (9::R))
      hState1 (by decide) (by decide) hCut1.symm
  obtain ⟨a3,V3,hWord3,hBound3,hi3,hCut3,hState3⟩ :=
    prefix36_normal_step V2 (9::R) ((a2+((a1+((a0+1)/10))/10))/10) ((a2+exitCarry V2.reverse 0)%10)
      1 9 hBound2 hi2 (List.cons_ne_nil 9 (R))
      hState2 (by decide) (by decide) hCut2.symm
  obtain ⟨a4,V4,hWord4,hBound4,hi4,hCut4,hState4⟩ :=
    prefix36_normal_step V3 (R) ((a3+((a2+((a1+((a0+1)/10))/10))/10))/10) ((a3+exitCarry V3.reverse 0)%10)
      8 9 hBound3 hi3 hRne
      hState3 (by decide) (by decide) hCut3.symm
  exact ⟨hMap,V4,((a4+((a3+((a2+((a1+((a0+1)/10))/10))/10))/10))/10),((a4+exitCarry V4.reverse 0)%10),hBound4,hi4,hCut4,hState4⟩

theorem phase30_phase32_seventeen_nine_eleven_impossible
    (D R A B : List Nat) (hD : bounded D) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0) (hAword : A=aligned R 0 0)
    (h30 : phase30Prefix D=6::4::5::9::9::R)
    (h32 : phase32AfterSecond A 18 1=(17::9::11::B)++[16]) : False := by
  obtain ⟨hAkeep,h32keep,P,hP,hRows⟩ :=
    phase32_seventeen_nine_eleven_prefix_sources R A B hR hA hRr hAword h32
  have hRne : R≠[] := by
    rcases hRows with h40 | h81014
    · rw [h40.1]; exact List.cons_ne_nil 4 (0::P)
    · rw [h81014.1]; exact List.cons_ne_nil 8 (10::14::P)
  obtain ⟨h30keep,V,i,p,hV,hi,hMap,hState⟩ :=
    phase30_six_four_five_nine_nine_cut D R hD hRne h30
  rcases hRows with ⟨hR40,hPr⟩ | ⟨hR81014,hPr⟩
  · have hCut : phase36Scan V i p=4::0::P := by
      simpa only [hR40] using hMap.symm
    obtain ⟨a,A0,hVword,hA0,hj,hTail,hNext⟩ :=
      prefix36_normal_step V (0::P) i p 1 4 hV hi
        (List.cons_ne_nil 0 P) hState (by decide) (by decide) hCut
    have hLower := four_five31_head_lower A0 ((a+i)/10)
      ((a+exitCarry A0.reverse 0)%10)
    have hPad : (a+exitCarry A0.reverse 0)%10≤0 := by
      simpa only [←hTail,List.headD_cons] using hLower
    have hBad : (3:Nat)≤1 :=
      four_five31_state_lower ((a+i)/10)
        ((a+exitCarry A0.reverse 0)%10) 3 (exitCarry A0.reverse 0) 0
        hj hNext hPad
    exact (by decide : ¬(3:Nat)≤1) hBad
  · have hCut : phase36Scan V i p=8::10::14::P := by
      simpa only [hR81014] using hMap.symm
    obtain ⟨a,A0,hVword,hA0,hj,hTail,hNext⟩ :=
      prefix36_normal_step V (10::14::P) i p 1 8 hV hi
        (List.cons_ne_nil 10 (14::P)) hState (by decide) (by decide) hCut
    obtain ⟨b,B0,hA0word,hB0,hk,hTail2,hNext2⟩ :=
      prefix36_normal_step A0 (14::P) ((a+i)/10)
        ((a+exitCarry A0.reverse 0)%10) 7 10 hA0 hj
        (List.cons_ne_nil 14 P) hNext (by decide) (by decide) hTail.symm
    have hUpper := prefix36_head_upper B0 ((b+(a+i)/10)/10)
      ((b+exitCarry B0.reverse 0)%10) 3 hB0 hNext2
    have hBad : (14:Nat)≤13 := by
      simpa only [←hTail2,List.headD_cons,Nat.reduceAdd] using hUpper
    exact (by decide : ¬(14:Nat)≤13) hBad

#print axioms phase32_seventeen_aligned_opening
#print axioms phase32_state_one_eleven_source
#print axioms phase32_seventeen_nine_eleven_prefix_sources
#print axioms phase30_six_four_five_nine_nine_cut
#print axioms phase30_phase32_seventeen_nine_eleven_impossible

end PhaseThirtyThirtyTwoLowThreeExclusion
end UniformCapLeftTailDynamics
