import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoLowThreeExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenTwelveExclusion
import Lean.PrivateName

/-! The high actual c3 row selects a same-word phase31 remainder
beginning 4,7,9. The complete phase30 and phase32 equations are retained.
The source9 aligned boundary is kept; the two other prefixes are removed
using the existing shifted-zero theorem on the entire bounded image.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseTwentyEightPrefix
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseThirtyTwoSeventeenNineFollowingUpper PhaseThirtySixPrefixBounds
open PhaseThirtyOneFourFiveNineNineSources PhaseThirtyThirtyTwoLowThreeExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightSixteenTenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c3_high_defect_four" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_defect_four_cell))
macro "c3_high_even_six" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSources.even_six_source_choices))
macro "c3_high_fifteen_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSources.aligned_six_fifteen_zero))
macro "c3_high_fifteen_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion.aligned_six_fifteen_head))
macro "c3_high_nonterminal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_nonterminal_step))

namespace PhaseThirtyThirtyTwoHighThreeSources

private theorem phase32_state_six_five_cell
    (a i s p : Nat) (ha : a≤18) (hi : i≤1) (hs : s≤1)
    (hState : p+i=6+(a+s)/10) (hHead : (a+i)%10+p=5) :
    a=9 ∧ i=1 ∧ s=0 := by
  have hp : 1≤p := by omega
  have hShift : (p-1)+i=5+(a+s)/10 := by omega
  have hFour : (a+i)%10+(p-1)=4 := by omega
  exact c3_high_defect_four a i s (p-1) ha hi hs hShift hFour

private theorem phase32_state_six_five_source
    (A B : List Nat) (u i : Nat) (hA : bounded A) (hi : i≤1)
    (hState : (u+exitCarry A.reverse 0)%10+i=6+exitCarry A.reverse 0)
    (hMap : phase32AfterSecond A u i=(5::B)++[16]) :
    ∃ V, A=9::V ∧ bounded V ∧ i=1 ∧ exitCarry V.reverse 0=0 ∧
      phase32AfterSecond V 9 1=B++[16] := by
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
        6+(a+exitCarry V.reverse 0)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hHead : (a+i)%10+(u+(a+exitCarry V.reverse 0)/10)%10=5 := by
      simpa only [phase32_after_second_cons,List.cons_append,List.headD_cons]
        using congrArg (fun W : List Nat => W.headD 0) hMap
    have hFixed := phase32_state_six_five_cell a i (exitCarry V.reverse 0)
      ((u+(a+exitCarry V.reverse 0)/10)%10) ha hi hr hState' hHead
    have hCut : phase32AfterSecond V a ((a+i)/10)=B++[16] := by
      have hh := hMap
      rw [phase32_after_second_cons] at hh
      exact (List.cons.inj hh).2
    exact ⟨V,by simp only [hFixed.1],hV,hFixed.2.1,hFixed.2.2,
      by simpa only [hFixed.1,hFixed.2.1,Nat.reduceAdd,Nat.reduceDiv] using hCut⟩

private theorem phase32_eight_fourteen_five_sources
    (L B : List Nat) (u i : Nat) (hL : bounded L) (hi : i≤1)
    (hState : (u+exitCarry L.reverse 0)%10+i=8+exitCarry L.reverse 0)
    (hMap : phase32AfterSecond L u i=(14::5::B)++[16]) :
    ∃ V, L=15::9::V ∧ bounded V ∧ exitCarry V.reverse 0=0 ∧
      phase32AfterSecond V 9 1=B++[16] := by
  obtain ⟨hSaved,a,A,hLshape,hA,ha,hj,hCut,hNext⟩ :=
    phase32_normal_complete_step L (5::B) u i 8 14 hL hi
      hState (by decide) (by decide) hMap
  have hr : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hStateA : (a+exitCarry A.reverse 0)%10+(a+i)/10=
      6+exitCarry A.reverse 0 := by
    simpa only [Nat.reduceSub] using hNext
  have hSix := c3_high_even_six a i (exitCarry A.reverse 0)
    ha hi hr hStateA
  obtain ⟨V,hAshape,hV,hInlet,hVr,hTail⟩ :=
    phase32_state_six_five_source A B a ((a+i)/10) hA hj hStateA hCut
  have ha15 : a=15 := by
    rcases hSix.1 with ha6 | ha15
    · have hBad : (0:Nat)=1 := by
        simpa only [ha6,Nat.reduceDiv] using hSix.2.symm.trans hInlet
      exact False.elim ((by decide : (0:Nat)≠1) hBad)
    · exact ha15
  exact ⟨V,by simpa only [ha15,hAshape] using hLshape,hV,hVr,hTail⟩

private theorem aligned_nine_zero_high_scalar
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (hPort : (a+r)/10=1)
    (hHead : a%10+(a+r)%10=9) :
    (a=9 ∨ a=14) ∧ r=1 := by
  have hlo : 9≤a := by omega
  by_cases h9 : a=9
  · exact ⟨Or.inl h9,by omega⟩
  · have ha10 : 10≤a := by omega
    have hm : a%10=a-10 := by omega
    have hn : (a+r)%10=a+r-10 := by omega
    rw [hm,hn] at hHead
    exact ⟨Or.inr (by omega),by omega⟩

theorem phase32_seventeen_fourteen_five_prefix_sources
    (R A B : List Nat) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0)
    (hAword : A=aligned R 0 0)
    (hMap : phase32AfterSecond A 18 1=(17::14::5::B)++[16]) :
    A=aligned R 0 0 ∧ phase32AfterSecond A 18 1=(17::14::5::B)++[16] ∧
      ∃ P V, bounded P ∧ bounded V ∧ exitCarry V.reverse 0=0 ∧
        phase32AfterSecond V 9 1=B++[16] ∧
        ((R=4::7::9::P ∧ A=8::15::9::V ∧ exitCarry P.reverse 0=1 ∧
            V=aligned P 0 0) ∨
         (R=4::7::14::P ∧ A=8::15::9::V ∧ exitCarry P.reverse 0=1 ∧
            V=aligned P 1 0) ∨
         (R=8::17::14::P ∧ A=17::15::9::V ∧ exitCarry P.reverse 0=0 ∧
            V=aligned P 1 0)) := by
  obtain ⟨hAkeep,hMapKeep,d,g,S,L,hRshape,hAshape,hS,hL,hLword,
    hRows,hCut,hState⟩ :=
    phase32_seventeen_aligned_opening R A (14::5::B) hR hA hRr hAword hMap
  have hi : g/10≤1 := by
    rcases hRows with hLow | hHigh
    · simpa only [hLow.2.1,Nat.reduceDiv] using (by decide : (0:Nat)≤1)
    · simpa only [hHigh.2.1,Nat.reduceDiv] using (by decide : (1:Nat)≤1)
  obtain ⟨V,hLshape,hV,hVr,hTail⟩ :=
    phase32_eight_fourteen_five_sources L B g (g/10) hL hi hState hCut
  have hAlign : aligned S 0 0=15::9::V := hLword.symm.trans hLshape
  refine ⟨hAword,hMap,?_⟩
  rcases hRows with ⟨hd4,hg8,hSr0⟩ | ⟨hd8,hg17,hSr1⟩
  · obtain ⟨a,U,hSshape,ha,hU,hrU,hPort,hHead,hRest⟩ :=
      aligned_zero_cons_inverse S (9::V) 15 0 hS hSr0 hAlign
    have hFixed := c3_high_fifteen_zero a (exitCarry U.reverse 0) 15
      hrU hPort hHead (Or.inr rfl)
    have hA7 : a=7 ∧ exitCarry U.reverse 0=1 := by
      rcases hFixed with hWrong | hRight
      · exact False.elim ((by decide : (15:Nat)≠6) hWrong.2.2)
      · exact ⟨hRight.1,hRight.2.1⟩
    have hAlignU : aligned U 0 0=9::V := by
      simpa only [hA7.1,Nat.reduceDiv] using hRest
    obtain ⟨b,P,hUshape,hb,hP,hrP,hPortP,hHeadP,hRestP⟩ :=
      aligned_zero_cons_inverse U V 9 1 hU hA7.2 hAlignU
    have hFixedP := aligned_nine_zero_high_scalar b (exitCarry P.reverse 0)
      hb hrP hPortP hHeadP
    refine ⟨P,V,hP,hV,hVr,hTail,?_⟩
    rcases hFixedP.1 with hb9 | hb14
    · refine Or.inl ⟨?_,?_,hFixedP.2,?_⟩
      · simpa only [hd4,hSshape,hA7.1,hUshape,hb9] using hRshape
      · simpa only [hg8,hLshape] using hAshape
      · simpa only [hb9,Nat.reduceDiv] using hRestP.symm
    · refine Or.inr (Or.inl ⟨?_,?_,hFixedP.2,?_⟩)
      · simpa only [hd4,hSshape,hA7.1,hUshape,hb14] using hRshape
      · simpa only [hg8,hLshape] using hAshape
      · simpa only [hb14,Nat.reduceDiv] using hRestP.symm
  · obtain ⟨a,U,hSshape,ha,hU,hrU,hPort,hHead,hRest⟩ :=
      aligned_zero_cons_inverse S (9::V) 15 1 hS hSr1 hAlign
    have hFixed := c3_high_fifteen_one a (exitCarry U.reverse 0) 15
      ha hrU hPort hHead.symm (Or.inr rfl)
    have hA17 : a=17 ∧ exitCarry U.reverse 0=1 := by
      rcases hFixed with hWrong | hRight
      · have hBad : (6:Nat)=15 := by
          simpa only [hWrong.1,hWrong.2,Nat.reduceAdd,Nat.reduceMod] using hHead
        exact False.elim ((by decide : (6:Nat)≠15) hBad)
      · exact hRight
    have hAlignU : aligned U 1 0=9::V := by
      simpa only [hA17.1,Nat.reduceDiv] using hRest
    have hNine := four_five31_nine_matching U V 1 hU (by decide) hA17.2 hAlignU
    rcases hNine with ⟨hBad,hUnused⟩ | ⟨hOne,P,hUshape,hP,hPr,hVword⟩
    · exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · exact ⟨P,V,hP,hV,hVr,hTail,Or.inr (Or.inr ⟨
        by simpa only [hd8,hSshape,hA17.1,hUshape] using hRshape,
        by simpa only [hg17,hLshape] using hAshape,hPr,hVword⟩)⟩

theorem phase36_zero_scan_reverse_zero
    (A Y : List Nat) (hA : bounded A) (hY : bounded Y)
    (hAr : exitCarry A.reverse 0=1)
    (hMap : Y=phase36Scan A 0 0) :
    Y=phase36Scan A 0 0 ∧ exitCarry Y.reverse 0=0 := by
  have hSame : Y=tenTwoPadZeroRemainder A := hMap
  have hWord : ShiftedZeroPrefix.word A.reverse (2+exitCarry A 0)=Y.reverse :=
    (reverse_ten_two_pad_zero_remainder A).symm.trans
      (congrArg List.reverse hSame.symm)
  have hWhole : ∀ x ∈ ShiftedZeroPrefix.word A.reverse (2+exitCarry A 0),
      x≤18 := by
    intro x hx
    have hmem : x∈Y.reverse := by simpa only [hWord] using hx
    exact hY x (List.mem_reverse.mp hmem)
  have hZero := ShiftedZeroPrefix.source_one_target_zero
    A.reverse (2+exitCarry A 0)
    (fun x hx => hA x (List.mem_reverse.mp hx)) hAr hWhole
  exact ⟨hMap,by simpa only [hWord] using hZero⟩

theorem phase36_excess_reverse_one_impossible
    (G Y : List Nat) (i p b : Nat) (hG : bounded G) (hY : bounded Y)
    (hi : i≤1) (hYr : exitCarry Y.reverse 0=1)
    (hState : p+i=b+exitCarry G.reverse 0)
    (hMap : phase36Scan G i p=(b+10)::Y) : False := by
  have hYne : Y≠[] := by
    intro hn
    have hBad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hYr
    exact (by decide : (0:Nat)≠1) hBad
  obtain ⟨a,A,hGshape,ha,hA,hNext,hr,hHead,hTail⟩ :=
    c3_high_nonterminal_step G Y i p (b+10) hG hi hYne hMap
  have hState' : p+i=b+(a+exitCarry A.reverse 0)/10 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hState
  have hFixed := c3_32_excess_cell a i (exitCarry A.reverse 0) p b
    ha hi hr hState' hHead.symm
  have hZeroMap : Y=phase36Scan A 0 0 := by
    simpa only [hFixed.1,hFixed.2.1,hFixed.2.2,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail
  have hZero := (phase36_zero_scan_reverse_zero A Y hA hY hFixed.2.2 hZeroMap).2
  exact (by decide : (0:Nat)≠1) (hZero.symm.trans hYr)

private theorem phase30_four_seven_fourteen_impossible
    (D P : List Nat) (hD : bounded D) (hP : bounded P)
    (hPr : exitCarry P.reverse 0=1)
    (h30 : phase30Prefix D=6::4::5::9::9::4::7::14::P) : False := by
  obtain ⟨hSaved,V,i,p,hV,hi,hMap,hState⟩ :=
    phase30_six_four_five_nine_nine_cut D (4::7::14::P) hD
      (List.cons_ne_nil 4 (7::14::P)) h30
  obtain ⟨a,A,hVshape,hA,hj,hTail,hNext⟩ :=
    prefix36_normal_step V (7::14::P) i p 1 4 hV hi
      (List.cons_ne_nil 7 (14::P)) hState (by decide) (by decide) hMap.symm
  obtain ⟨b,B,hAshape,hB,hk,hTail2,hNext2⟩ :=
    prefix36_normal_step A (14::P) ((a+i)/10)
      ((a+exitCarry A.reverse 0)%10) 3 7 hA hj
      (List.cons_ne_nil 14 P)
      (by simpa only [Nat.reduceSub] using hNext)
      (by decide) (by decide) hTail.symm
  exact phase36_excess_reverse_one_impossible B P
    ((b+(a+i)/10)/10) ((b+exitCarry B.reverse 0)%10) 4 hB hP hk hPr
    (by simpa only [Nat.reduceSub] using hNext2) hTail2.symm

private theorem phase30_eight_seventeen_fourteen_impossible
    (D P : List Nat) (hD : bounded D) (hP : bounded P)
    (h30 : phase30Prefix D=6::4::5::9::9::8::17::14::P) : False := by
  obtain ⟨hSaved,V,i,p,hV,hi,hMap,hState⟩ :=
    phase30_six_four_five_nine_nine_cut D (8::17::14::P) hD
      (List.cons_ne_nil 8 (17::14::P)) h30
  obtain ⟨a,A,hVshape,hA,hj,hTail,hNext⟩ :=
    prefix36_normal_step V (17::14::P) i p 1 8 hV hi
      (List.cons_ne_nil 17 (14::P)) hState (by decide) (by decide) hMap.symm
  have hYP : bounded (14::P) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx14 | hxP
    · subst x; decide
    · exact hP x hxP
  have hrP : exitCarry P.reverse 0≤1 :=
    exit_bound P.reverse 0 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
  have hFourteen : ∀ r : Nat, r≤1 → (14+r)/10=1 := by
    intro r hr
    omega
  have hYr : exitCarry (14::P).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hFourteen _ hrP
  exact phase36_excess_reverse_one_impossible A (14::P)
    ((a+i)/10) ((a+exitCarry A.reverse 0)%10) 7 hA hYP hj hYr
    (by simpa only [Nat.reduceSub] using hNext) hTail.symm

theorem phase30_phase32_seventeen_fourteen_five_sources
    (D R A B : List Nat) (hD : bounded D) (hR : bounded R) (hA : bounded A)
    (hRr : exitCarry R.reverse 0=0) (hAword : A=aligned R 0 0)
    (h30 : phase30Prefix D=6::4::5::9::9::R)
    (h32 : phase32AfterSecond A 18 1=(17::14::5::B)++[16]) :
    phase30Prefix D=6::4::5::9::9::R ∧ A=aligned R 0 0 ∧
      phase32AfterSecond A 18 1=(17::14::5::B)++[16] ∧
      ∃ P V, bounded P ∧ bounded V ∧ R=4::7::9::P ∧ A=8::15::9::V ∧
        exitCarry P.reverse 0=1 ∧ exitCarry V.reverse 0=0 ∧
        V=aligned P 0 0 ∧ phase32AfterSecond V 9 1=B++[16] := by
  obtain ⟨hAkeep,h32keep,P,V,hP,hV,hVr,hCut,hRows⟩ :=
    phase32_seventeen_fourteen_five_prefix_sources R A B hR hA hRr hAword h32
  refine ⟨h30,hAword,h32,?_⟩
  rcases hRows with ⟨hR479,hAword2,hPr,hVword⟩ |
    ⟨hR4714,hAword2,hPr,hVword⟩ | ⟨hR81714,hAword2,hPr,hVword⟩
  · exact ⟨P,V,hP,hV,hR479,hAword2,hPr,hVr,hVword,hCut⟩
  · have hBad30 : phase30Prefix D=6::4::5::9::9::4::7::14::P := by
      simpa only [hR4714] using h30
    exact False.elim (phase30_four_seven_fourteen_impossible D P hD hP hPr hBad30)
  · have hBad30 : phase30Prefix D=6::4::5::9::9::8::17::14::P := by
      simpa only [hR81714] using h30
    exact False.elim (phase30_eight_seventeen_fourteen_impossible D P hD hP hBad30)

#print axioms phase32_state_six_five_cell
#print axioms phase32_state_six_five_source
#print axioms phase32_eight_fourteen_five_sources
#print axioms aligned_nine_zero_high_scalar
#print axioms phase32_seventeen_fourteen_five_prefix_sources
#print axioms phase36_zero_scan_reverse_zero
#print axioms phase36_excess_reverse_one_impossible
#print axioms phase30_four_seven_fourteen_impossible
#print axioms phase30_eight_seventeen_fourteen_impossible
#print axioms phase30_phase32_seventeen_fourteen_five_sources

end PhaseThirtyThirtyTwoHighThreeSources
end UniformCapLeftTailDynamics
