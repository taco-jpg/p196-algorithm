import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenOneSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
import Lean.PrivateName

/-! The first corrected c7 low row is excluded using the SAME full phase28
terminal10 and phase30 residual. Every actual aligned suffix and scan inlet
is retained. Existing scalar classifiers are reused; no finite census is
introduced. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyEightPrefix PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixCommonSources PhaseTwentyEightThirtyLowSources
open PhaseTwentyEightThirtyHighThreeSources PhaseThirtyThirtyTwoLowThreeExclusion
open PhaseThirtyThirtyTwoHighThreeSources PhaseThirtyOneFourEighteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_first_three_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.phase34_three_normal_cut))
macro "c7_first_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.phase34_first_bounds))
macro "c7_first_one" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenOneSources
    `UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenThirteenSevenOneSources.first_one_inlet_one))
macro "c7_first_nine_matching" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneFourEighteenSources
    `UniformCapLeftTailDynamics.PhaseThirtyOneFourEighteenSources.aligned_nine_matching_port_scalar))
macro "c7_first_nine_high" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeSources
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoHighThreeSources.aligned_nine_zero_high_scalar))
macro "c7_first_three_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixThreeSevenSources
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixThreeSevenSources.three_seven_scan_cell))

namespace PhaseTwentyEightThirtySevenFirstExclusion

private theorem aligned_eighteen_high_reverse_impossible
    (S W : List Nat) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1)
    (hMap : aligned S 0 1=18::W) : False := by
  cases S with
  | nil =>
    have hBad : (0:Nat)=18 := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left,List.headD_nil,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hMap
    exact (by decide : (0:Nat)≠18) hBad
  | cons a A =>
    have ha : a≤18 := hS a List.mem_cons_self
    have hA : bounded A := fun x hx => hS x (List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hHead : (a+0)%10+(a+exitCarry A.reverse 1)%10=18 := by
      simpa only [aligned_cons,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hMap
    have hRows := thirtyone_eighteen_source_scalar a (exitCarry A.reverse 1) 0
      ha hr (by decide) hHead
    rcases hRows with ⟨ha8,hr1,hBad⟩ | ⟨ha9,hr0,hi0⟩ | ⟨ha18,hr1,hBad⟩
    · exact (by decide : (0:Nat)≠1) hBad
    · have hBad : (0:Nat)=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,ha9,hr0,
          Nat.reduceAdd,Nat.reduceDiv] using hSr
      exact (by decide : (0:Nat)≠1) hBad
    · exact (by decide : (0:Nat)≠1) hBad

private theorem phase30_inlet_zero_three_impossible
    (C V P : List Nat) (hC : bounded C) (hV : bounded V)
    (hCr : exitCarry C.reverse 1=0) (hVword : V=aligned C 1 1)
    (hScan : phase36Scan V 0 (3+exitCarry V.reverse 0)=3::0::9::P) :
    False := by
  obtain ⟨g,G,hVshape,hg,hG,hInlet,hq,hHead,hTail⟩ :=
    c3_high_nonterminal_step V (0::9::P) 0 (3+exitCarry V.reverse 0) 3
      hV (by decide) (List.cons_ne_nil 0 (9::P)) hScan
  have hCell : g%10+3+(g+exitCarry G.reverse 0)/10=3 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry,
      Nat.add_zero,Nat.add_assoc] using hHead.symm
  have hRows := c7_first_three_cell g (exitCarry G.reverse 0) 3
    hg hq (Or.inl rfl) hCell
  have hg0 : g=0 := by
    rcases hRows with ⟨h3,hg0⟩ | ⟨hBad,hg4⟩ | ⟨hBad,hg13⟩
    · exact hg0
    · exact False.elim ((by decide : (3:Nat)≠7) hBad)
    · exact False.elim ((by decide : (3:Nat)≠7) hBad)
  exact aligned_one_low_head_nonzero C V hC hCr hVword
    (by simp only [hVshape,hg0,List.headD_cons])

private theorem phase28_phase30_low_three_zero_nine_impossible
    (D C V P : List Nat) (hD : bounded D) (hC : bounded C) (hV : bounded V)
    (hPne : P≠[]) (hCr : exitCarry C.reverse 1=0)
    (hVword : V=aligned C 0 1)
    (h28 : phase28Prefix D=(10::6::5::4::5::6::C)++[10])
    (hScan : phase36Scan V 1 (2+exitCarry V.reverse 0)=3::0::9::P) :
    False := by
  obtain ⟨h28Keep,X,i,p,hX,hi,hStateX,hCutX⟩ :=
    phase28_ten_six_five_complete_cut D (4::5::6::C) hD h28
  obtain ⟨J,j,q,hJ,hj,hStateJ,hCutJ⟩ :=
    c7_first_three_cut X C i p 2 4 5 6 hX hi hStateX
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hCutX
  have hStateJ' : q+j=3+exitCarry J.reverse 1 := by
    simpa only [Nat.reduceSub] using hStateJ
  obtain ⟨a,A,g,G,hCshape,ha,hA,hg,hG,hVshape,hGword,hgdef,hr,hq,hHead,hTail⟩ :=
    high3_2830_aligned_step C V (0::9::P) 0 1 (2+exitCarry V.reverse 0) 3
      hC hV (by decide) (List.cons_ne_nil 0 (9::P)) hVword hScan
  have hPortA : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hCell : (g+1)%10+2+(g+exitCarry G.reverse 0)/10=3 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
      using hHead.symm
  have hOneCell : (g+1)%10+(g+exitCarry G.reverse 0)/10=1 :=
    Nat.add_right_cancel
      (show ((g+1)%10+(g+exitCarry G.reverse 0)/10)+2=1+2 from
        (Nat.add_right_comm ((g+1)%10) ((g+exitCarry G.reverse 0)/10) 2).trans hCell)
  have hFirstRows := c7_first_one g (exitCarry G.reverse 0) hg hq hOneCell
  have hBoundA := c7_first_bounds J A j q 3 a hJ hj hStateJ'
    (by simpa only [hCshape] using hCutJ)
  have hFirst : a=4 ∧ exitCarry A.reverse 1=1 ∧ g=9 ∧
      exitCarry G.reverse 0=1 := by
    rcases hFirstRows with hg0 | ⟨hg9,hq1⟩
    · have hZero : a%10+(a+exitCarry A.reverse 1)%10=0 := by
        simpa only [hg0,Nat.add_zero] using hgdef.symm
      have hModZero : (a+exitCarry A.reverse 1)%10=0 :=
        (Nat.eq_zero_of_add_eq_zero hZero).2
      have hSumZero : a+exitCarry A.reverse 1=0 := by
        simpa only [hModZero,hPortA,Nat.mul_zero,Nat.zero_add]
          using (Nat.mod_add_div (a+exitCarry A.reverse 1) 10).symm
      have ha0 : a=0 := (Nat.eq_zero_of_add_eq_zero hSumZero).1
      have hBad : (3:Nat)≤1 := by simpa only [ha0,Nat.reduceAdd] using hBoundA.1
      exact False.elim ((by decide : ¬(3:Nat)≤1) hBad)
    · have hNine := c7_first_nine_matching a (exitCarry A.reverse 1) 0
        ha hr (by decide) hPortA
        (by simpa only [hg9] using hgdef.symm)
      rcases hNine with ⟨ha4,hr1,h0,hNext⟩ | ⟨ha14,hr0,hBad,hNext⟩
      · exact ⟨ha4,hr1,hg9,hq1⟩
      · exact False.elim ((by decide : (0:Nat)≠1) hBad)
  obtain ⟨ha4,hAr1,hg9,hGr1⟩ := hFirst
  have hGaligned : G=aligned A 0 1 := by
    simpa only [ha4,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have hScanG : phase36Scan G 1 0=0::9::P := by
    simpa only [hg9,hGr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail.symm
  obtain ⟨d,S,z,L,hAshape,hd,hS,hz,hL,hGshape,hLword,hzdef,hrS,hqL,hHead2,hTail2⟩ :=
    high3_2830_aligned_step A G (9::P) 0 1 0 0 hA hG
      (by decide) (List.cons_ne_nil 9 P) hGaligned hScanG
  have hzMod : (z+1)%10=0 := by simpa only [Nat.add_zero] using hHead2.symm
  have hPortG : (z+exitCarry L.reverse 0)/10=1 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry] using hGr1
  have hNextRows := c7_first_one z (exitCarry L.reverse 0) hz hqL
    (by simp only [hzMod,hPortG,Nat.zero_add])
  have hNext : z=9 ∧ exitCarry L.reverse 0=1 := by
    rcases hNextRows with hz0 | hPair
    · have hBad : (1:Nat)=0 := by
        simpa only [hz0,Nat.reduceAdd,Nat.reduceMod] using hzMod
      exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · exact hPair
  obtain ⟨hz9,hLr⟩ := hNext
  have hPortD : (d+exitCarry S.reverse 1)/10=1 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr1
  have hNine := c7_first_nine_high d (exitCarry S.reverse 1) hd hrS hPortD
    (by simpa only [hz9,Nat.add_zero] using hzdef.symm)
  obtain ⟨hJKeep,b,K,hJshape,hb,hK,hiK,hCutK,hStateK⟩ :=
    phase34_normal_complete_step J A j q 3 4 hJ hj hStateJ'
      (by decide) (by decide)
      (by simpa only [hCshape,ha4] using hCutJ)
  have hStateK' : (b+exitCarry K.reverse 1)%10+(b+j)/10=
      1+exitCarry K.reverse 1 := by
    simpa only [Nat.reduceSub] using hStateK
  have hBoundD := c7_first_bounds K S ((b+j)/10)
    ((b+exitCarry K.reverse 1)%10) 1 d hK hiK hStateK'
    (by simpa only [hAshape] using hCutK)
  have hd9 : d=9 := by
    rcases hNine.1 with hd9 | hd14
    · exact hd9
    · have hBad : (14:Nat)≤11 := by
        simpa only [hd14,Nat.reduceAdd] using hBoundD.2
      exact False.elim ((by decide : ¬(14:Nat)≤11) hBad)
  have hLaligned : L=aligned S 0 1 := by
    simpa only [hd9,Nat.reduceAdd,Nat.reduceDiv] using hLword
  have hScanL : phase36Scan L 1 0=9::P := by
    simpa only [hz9,hLr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hTail2.symm
  obtain ⟨k,W,hLshape,hW,hNext,hCutW,hNextW⟩ :=
    prefix36_normal_step L P 1 0 0 9 hL (by decide) hPne
      (by simp only [hLr,Nat.reduceAdd])
      (by decide) (by decide) hScanL
  have hk : k≤18 := hL k (by rw [hLshape]; exact List.mem_cons_self)
  have hqW : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hNineState := c3_32_odd_choices k 1 (exitCarry W.reverse 0) 9
    hk (by decide) hqW (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (by simpa only [Nat.reduceSub] using hNextW)
  have hk18 : k=18 := by
    rcases hNineState.1 with hk9 | hk18
    · have hBad : (1:Nat)=0 := by
        simpa only [hk9,Nat.reduceAdd,Nat.reduceDiv] using hNineState.2
      exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · exact hk18
  exact aligned_eighteen_high_reverse_impossible S W hS hNine.2
    (by simpa only [hk18] using hLaligned.symm.trans hLshape)

theorem phase28_phase30_c7_first_row_impossible
    (D T U P : List Nat) (hD : bounded D) (hT : bounded T) (hU : bounded U)
    (hPne : P≠[]) (hTr : exitCarry T.reverse 1=0)
    (hUword : U=aligned T 0 1)
    (h28 : phase28Prefix D=(10::6::5::T)++[10])
    (h30 : phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::3::0::9::P) :
    False := by
  obtain ⟨h28Keep,hUKeep,h30Keep,C,V,hC,hV,hCr,hRows⟩ :=
    phase28_phase30_nine_nine_four_sources D T U (3::0::9::P)
      hD hT hU (List.cons_ne_nil 3 (0::9::P)) hTr hUword h28 h30
  rcases hRows with ⟨hTshape,hUshape,hVword,hScan⟩ |
    ⟨hTshape,hUshape,hVword,hScan⟩
  · exact phase28_phase30_low_three_zero_nine_impossible D C V P hD hC hV
      hPne hCr hVword (by simpa only [hTshape] using h28) hScan
  · exact phase30_inlet_zero_three_impossible C V P hC hV hCr hVword hScan

#print axioms phase28_phase30_c7_first_row_impossible

end PhaseTwentyEightThirtySevenFirstExclusion
end UniformCapLeftTailDynamics
