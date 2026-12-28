import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenFirstFour
import Lean.PrivateName

/-! The surviving c7 suffix7,10 selects one actual phase28/30 source
family. Full terminal10 cuts, both true inlets, the same aligned source
and the complete later scan are retained. Existing scalar classifiers
are reused without a finite census. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyEightPrefix PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixCommonSources PhaseTwentyEightThirtyLowSources
open PhaseTwentyEightThirtyHighThreeSources PhaseThirtyThirtyTwoLowThreeExclusion
open PhaseThirtyThirtyTwoHighThreeSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_second_aligned_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.aligned_scan_normal_step))

macro "c7_second_four" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.normal_four_source_choices))

macro "c7_second_four_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.aligned_four_thirteen_choices))

macro "c7_second_even_six" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSources.even_six_source_choices))

macro "c7_second_six_low" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSources.aligned_six_fifteen_zero))

macro "c7_second_six_high" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenFirstFour
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenFirstFour.aligned_six_fifteen_high))

macro "c7_second_three_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.phase34_three_normal_cut))

macro "c7_second_deficit_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.phase34_deficit_following_lower))

macro "c7_second_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.phase34_first_bounds))

namespace PhaseTwentyEightThirtySevenSecondSources

private theorem phase30_seven_ten_aligned_pair
    (C V P : List Nat) (l i p : Nat)
    (hC : bounded C) (hV : bounded V) (hPne : P≠[])
    (hl : l=0 ∨ l=1) (hi : i≤1)
    (hCr : exitCarry C.reverse 1=0) (hVword : V=aligned C l 1)
    (hState : p+i=3+exitCarry V.reverse 0)
    (hMap : phase36Scan V i p=7::10::P) :
    ∃ a d S L g k, bounded S ∧ bounded L ∧
      C=a::d::S ∧ V=g::k::L ∧ L=aligned S (d/10) 1 ∧
      P=phase36Scan L (k/10) ((k+exitCarry L.reverse 0)%10) ∧
      ((l=0 ∧
        ((a=2 ∧ g=4 ∧
          ((d=3 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=7 ∧ exitCarry S.reverse 1=1 ∧ k=15))) ∨
         (a=6 ∧ g=13 ∧
          ((d=13 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=17 ∧ exitCarry S.reverse 1=1 ∧ k=15))))) ∨
       (l=1 ∧
        ((a=1 ∧ g=4 ∧
          ((d=13 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=17 ∧ exitCarry S.reverse 1=1 ∧ k=15))) ∨
         (a=6 ∧ g=13 ∧
          ((d=3 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=7 ∧ exitCarry S.reverse 1=1 ∧ k=15)))))) := by
  obtain ⟨a,A,g,G,hCshape,ha,hA,hg,hG,hVshape,hGword,hgdef,hr,hq,hCut,hNext⟩ :=
    c7_second_aligned_step C V (10::P) l i p 3 7 hC hV hi
      (List.cons_ne_nil 10 P) hVword hState (by decide) (by decide) hMap
  have hFour := c7_second_four g i (exitCarry G.reverse 0)
    hg hi hq (by simpa only [Nat.reduceSub] using hNext)
  have hPortA : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hFirst := c7_second_four_source a (exitCarry A.reverse 1) l g
    ha hr hl hPortA hgdef hFour.1
  have hInletA : (a+l)/10=0 := by
    rcases hFirst with ⟨hl0,hRows⟩ | ⟨hl1,hRows⟩
    · rcases hRows with h2 | h6
      · simp only [h2.1,hl0,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [h6.1,hl0,Nat.reduceAdd,Nat.reduceDiv]
    · rcases hRows with h1 | h6
      · simp only [h1.1,hl1,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [h6.1,hl1,Nat.reduceAdd,Nat.reduceDiv]
  have hGaligned : G=aligned A 0 1 := by simpa only [hInletA] using hGword
  have hgInlet : g/10≤1 := by
    simpa only [Nat.add_zero] using six_exclusion_carry_bit g 0 hg (by decide)
  have hScanG : phase36Scan G (g/10) ((g+exitCarry G.reverse 0)%10)=10::P := by
    simpa only [hFour.2] using hCut.symm
  have hStateG : (g+exitCarry G.reverse 0)%10+g/10=
      4+exitCarry G.reverse 0 := by
    simpa only [hFour.2,Nat.reduceSub] using hNext
  obtain ⟨d,S,k,L,hAshape,hd,hS,hk,hL,hGshape,hLword,hkdef,hrS,hqL,hTail,hNextL⟩ :=
    c7_second_aligned_step A G P 0 (g/10) ((g+exitCarry G.reverse 0)%10)
      4 10 hA hG hgInlet hPne hGaligned hStateG
      (by decide) (by decide) hScanG
  have hSix := c7_second_even_six k (g/10) (exitCarry L.reverse 0)
    hk hgInlet hqL (by simpa only [Nat.reduceSub] using hNextL)
  have hPortD : (d+exitCarry S.reverse 1)/10=exitCarry A.reverse 1 := by
    simp only [hAshape,List.reverse_cons,exit_append,exitCarry]
  refine ⟨a,d,S,L,g,k,hS,hL,?_,?_,?_,?_,?_⟩
  · simpa only [hAshape] using hCshape
  · simpa only [hGshape] using hVshape
  · simpa only [Nat.add_zero] using hLword
  · simpa only [hSix.2] using hTail
  · rcases hFirst with ⟨hl0,hRows⟩ | ⟨hl1,hRows⟩
    · left
      refine ⟨hl0,?_⟩
      rcases hRows with ⟨ha2,hr0,hg4⟩ | ⟨ha6,hr1,hg13⟩
      · exact Or.inl ⟨ha2,hg4,
          c7_second_six_low d (exitCarry S.reverse 1) k hrS
            (hPortD.trans hr0) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hSix.1)⟩
      · exact Or.inr ⟨ha6,hg13,
          c7_second_six_high d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr1) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hSix.1)⟩
    · right
      refine ⟨hl1,?_⟩
      rcases hRows with ⟨ha1,hr1,hg4⟩ | ⟨ha6,hr0,hg13⟩
      · exact Or.inl ⟨ha1,hg4,
          c7_second_six_high d (exitCarry S.reverse 1) k hd hrS
            (hPortD.trans hr1) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hSix.1)⟩
      · exact Or.inr ⟨ha6,hg13,
          c7_second_six_low d (exitCarry S.reverse 1) k hrS
            (hPortD.trans hr0) (by simpa only [Nat.add_zero] using hkdef.symm)
            (by simpa only [Nat.reduceAdd] using hSix.1)⟩

private theorem phase34_excess_three_complete
    (G T : List Nat) (i p : Nat) (hG : bounded G) (hi : i≤1)
    (hState : p+i=3+exitCarry G.reverse 1)
    (hMap : phase34Scan G i p=(13::T)++[10]) :
    ∃ K, G=9::K ∧ bounded K ∧ i=0 ∧ exitCarry K.reverse 1=1 ∧
      phase34Scan K 0 0=T++[10] := by
  cases G with
  | nil =>
    have hBad : ([] : List Nat)=T++[10] := by
      simpa only [phase34Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hMap
    have hLen : (0:Nat)=T.length+1 := by
      simpa only [List.length_nil,List.length_append,List.length_cons,
        Nat.zero_add] using congrArg List.length hBad
    exact Nat.noConfusion hLen
  | cons a A =>
    have ha : a≤18 := hG a List.mem_cons_self
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hState' : p+i=3+(a+exitCarry A.reverse 1)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hState
    have hPair := List.cons.inj ((phase34_scan_cons a A i p).symm.trans hMap)
    have hFixed := c3_32_excess_cell a i (exitCarry A.reverse 1) p 3
      ha hi hr hState' hPair.1
    refine ⟨A,?_,hA,hFixed.2.1,hFixed.2.2,?_⟩
    · simp only [hFixed.1]
    · simpa only [hFixed.1,hFixed.2.1,hFixed.2.2,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hPair.2

theorem phase28_phase30_c7_second_complete_sources
    (D T U P : List Nat) (hD : bounded D) (hT : bounded T) (hU : bounded U)
    (hPne : P≠[]) (hTr : exitCarry T.reverse 1=0)
    (hUword : U=aligned T 0 1)
    (h28 : phase28Prefix D=(10::6::5::T)++[10])
    (h30 : phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::P) :
    phase28Prefix D=(10::6::5::T)++[10] ∧ U=aligned T 0 1 ∧
      phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::P ∧
      ∃ S L K, bounded S ∧ bounded L ∧ bounded K ∧
        T=4::5::6::6::13::S ∧ U=8::10::12::13::6::L ∧
        exitCarry S.reverse 1=0 ∧ L=aligned S 1 1 ∧
        phase36Scan L 0 (6+exitCarry L.reverse 0)=P ∧
        exitCarry K.reverse 1=1 ∧ phase34Scan K 0 0=S++[10] := by
  obtain ⟨h28Saved,hWordSaved,h30Saved,C,V,hC,hV,hCr,hCases⟩ :=
    phase28_phase30_nine_nine_four_sources D T U (7::10::P) hD hT hU
      (List.cons_ne_nil 7 (10::P)) hTr hUword h28 h30
  refine ⟨h28,hUword,h30,?_⟩
  rcases hCases with ⟨hTshape,hUshape,hVword,hScan⟩ |
    ⟨hTshape,hUshape,hVword,hScan⟩
  · obtain ⟨a,d,S,L,g,k,hS,hL,hCshape,hVshape,hLword,hPscan,hTailRows⟩ :=
      phase30_seven_ten_aligned_pair C V P 0 1 (2+exitCarry V.reverse 0)
        hC hV hPne (Or.inl rfl) (by decide) hCr hVword
        (by simpa only [Nat.reduceAdd] using Nat.add_right_comm 2 (exitCarry V.reverse 0) 1) hScan
    have hRows :
        (a=2 ∧ g=4 ∧
          ((d=3 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=7 ∧ exitCarry S.reverse 1=1 ∧ k=15))) ∨
        (a=6 ∧ g=13 ∧
          ((d=13 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=17 ∧ exitCarry S.reverse 1=1 ∧ k=15))) := by
      rcases hTailRows with ⟨h0,hR⟩ | ⟨h1,hR⟩
      · exact hR
      · exact False.elim ((by decide : (0:Nat)≠1) h1)
    have h28Full : phase28Prefix D=(10::6::5::4::5::6::a::d::S)++[10] := by
      simpa only [hTshape,hCshape] using h28
    obtain ⟨h28Keep,G,j,q,hG,hj,hStateG,hCutG⟩ :=
      phase28_ten_six_five_complete_cut D (4::5::6::a::d::S) hD h28Full
    obtain ⟨J,i,p,hJ,hi,hStateJ,hCutJ⟩ :=
      c7_second_three_cut G (a::d::S) j q 2 4 5 6 hG hj hStateG
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hCutG
    have hsJ : p+i=3+exitCarry J.reverse 1 := by
      simpa only [Nat.reduceSub] using hStateJ
    rcases hRows with ⟨ha2,hg4,hDrows⟩ | ⟨ha6,hg13,hDrows⟩
    · have hLower := c7_second_deficit_lower J S i p 3 2 d
        hJ hi hsJ (by decide) (by simpa only [ha2] using hCutJ)
      rcases hDrows with ⟨hd3,hrS,hk6⟩ | ⟨hd7,hrS,hk15⟩
      · have hBad : (9:Nat)≤3 := by simpa only [hd3] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤3) hBad)
      · have hBad : (9:Nat)≤7 := by simpa only [hd7] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤7) hBad)
    · obtain ⟨hKeepJ,x,A,hJshape,hx,hA,hiA,hCutA,hStateA⟩ :=
        phase34_normal_complete_step J (d::S) i p 3 6 hJ hi hsJ
          (by decide) (by decide) (by simpa only [ha6] using hCutJ)
      have hsA : (x+exitCarry A.reverse 1)%10+(x+i)/10=
          3+exitCarry A.reverse 1 := by simpa only [Nat.reduceSub] using hStateA
      have hUpper := (c7_second_bounds A S ((x+i)/10)
        ((x+exitCarry A.reverse 1)%10) 3 d hA hiA hsA hCutA).2
      rcases hDrows with ⟨hd13,hrS,hk6⟩ | ⟨hd17,hrS,hk15⟩
      · obtain ⟨K,hAshape,hK,hi0,hKr,hCutK⟩ :=
          phase34_excess_three_complete A S ((x+i)/10)
            ((x+exitCarry A.reverse 1)%10) hA hiA hsA
            (by simpa only [hd13] using hCutA)
        have hrL : exitCarry L.reverse 0≤1 :=
          exit_bound L.reverse 0 (by decide)
            (fun y hy => hL y (List.mem_reverse.mp hy))
        have hMod : (6+exitCarry L.reverse 0)%10=6+exitCarry L.reverse 0 :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
            (Nat.add_le_add_left hrL 6) (by decide : (6:Nat)+1<10))
        refine ⟨S,L,K,hS,hL,hK,?_,?_,hrS,?_,?_,hKr,hCutK⟩
        · simpa only [hCshape,ha6,hd13] using hTshape
        · simpa only [hVshape,hg13,hk6] using hUshape
        · simpa only [hd13,Nat.reduceDiv] using hLword
        · simpa only [hk6,Nat.reduceDiv,hMod] using hPscan.symm
      · have hBad : (17:Nat)≤13 := by
          simpa only [hd17,Nat.reduceAdd] using hUpper
        exact False.elim ((by decide : ¬(17:Nat)≤13) hBad)
  · obtain ⟨a,d,S,L,g,k,hS,hL,hCshape,hVshape,hLword,hPscan,hTailRows⟩ :=
      phase30_seven_ten_aligned_pair C V P 1 0 (3+exitCarry V.reverse 0)
        hC hV hPne (Or.inr rfl) (by decide) hCr hVword
        (by simp only [Nat.add_zero]) hScan
    have hRows :
        (a=1 ∧ g=4 ∧
          ((d=13 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=17 ∧ exitCarry S.reverse 1=1 ∧ k=15))) ∨
        (a=6 ∧ g=13 ∧
          ((d=3 ∧ exitCarry S.reverse 1=0 ∧ k=6) ∨
           (d=7 ∧ exitCarry S.reverse 1=1 ∧ k=15))) := by
      rcases hTailRows with ⟨h0,hR⟩ | ⟨h1,hR⟩
      · exact False.elim ((by decide : (1:Nat)≠0) h0)
      · exact hR
    have h28Full : phase28Prefix D=(10::6::5::8::10::11::a::d::S)++[10] := by
      simpa only [hTshape,hCshape] using h28
    obtain ⟨h28Keep,G,j,q,hG,hj,hStateG,hCutG⟩ :=
      phase28_ten_six_five_complete_cut D (8::10::11::a::d::S) hD h28Full
    obtain ⟨J,i,p,hJ,hi,hStateJ,hCutJ⟩ :=
      c7_second_three_cut G (a::d::S) j q 2 8 10 11 hG hj hStateG
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hCutG
    have hsJ : p+i=7+exitCarry J.reverse 1 := by
      simpa only [Nat.reduceSub] using hStateJ
    rcases hRows with ⟨ha1,hg4,hDrows⟩ | ⟨ha6,hg13,hDrows⟩
    · have hLower := (c7_second_bounds J (d::S) i p 7 a hJ hi hsJ hCutJ).1
      have hBad : (7:Nat)≤2 := by
        simpa only [ha1,Nat.reduceAdd] using hLower
      exact False.elim ((by decide : ¬(7:Nat)≤2) hBad)
    · have hLower := c7_second_deficit_lower J S i p 7 6 d
        hJ hi hsJ (by decide) (by simpa only [ha6] using hCutJ)
      rcases hDrows with ⟨hd3,hrS,hk6⟩ | ⟨hd7,hrS,hk15⟩
      · have hBad : (9:Nat)≤3 := by simpa only [hd3] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤3) hBad)
      · have hBad : (9:Nat)≤7 := by simpa only [hd7] using hLower
        exact False.elim ((by decide : ¬(9:Nat)≤7) hBad)

#print axioms phase28_phase30_c7_second_complete_sources

end PhaseTwentyEightThirtySevenSecondSources
end UniformCapLeftTailDynamics
