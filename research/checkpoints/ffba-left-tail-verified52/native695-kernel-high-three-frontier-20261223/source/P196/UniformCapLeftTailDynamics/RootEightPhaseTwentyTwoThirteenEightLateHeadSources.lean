import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenSourceRefinement
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoReflectedOneZeroScanObstruction
import Lean.PrivateName

/-! The SAME13,8,4 phase22 word reaches defect0. Its next source head is
9 or10. The10/reverse1 row is excluded by the existing terminal4
obstruction, retaining both complete phase22/24 maps throughout.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwoReflectedOneZeroScanObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoThirteenEightLateHeadSources

macro "thirteen_eight_late_excess_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenSourceRefinement
    `UniformCapLeftTailDynamics.PhaseTwentyTwoSeventeenEighteenSourceRefinement.padded_four_excess_cut))

theorem phase22_thirteen_eight_four_complete_cut
    (P T : List Nat) (hP : bounded P) (hTne : T≠[])
    (hmap : 13::8::4::T=paddedScan P 1 1
      (8+exitCarry P.reverse 1) 4) :
    (13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4) ∧
    T.headD 0≤10 ∧
    ∃ F i p, bounded F ∧ i≤1 ∧
      p+i=exitCarry F.reverse 1 ∧ T=paddedScan F i 1 p 4 := by
  obtain ⟨a,G,hPs,hG,ha,hi1,hCut1,hState1⟩ :=
    seventeen_eighteen_normal_cut P (8::4::T) 1
      (8+exitCarry P.reverse 1) 9 13 hP (by decide)
      (by intro hz; cases hz) (by omega) hmap (by decide) (by decide)
  obtain ⟨b,N,hGs,hN,hb,hi2,hCut2,hState2⟩ :=
    seventeen_eighteen_normal_cut G (4::T) ((a+1)/10)
      ((a+exitCarry G.reverse 1)%10) 4 8 hG hi1
      (by intro hz; cases hz)
      (by simpa only [Nat.reduceSub] using hState1)
      hCut1 (by decide) (by decide)
  obtain ⟨c,F,hNs,hF,hc,hi3,hCut3,hState3⟩ :=
    seventeen_eighteen_normal_cut N T ((b+(a+1)/10)/10)
      ((b+exitCarry N.reverse 1)%10) 4 4 hN hi2 hTne
      (by simpa only [Nat.reduceSub] using hState2)
      hCut2 (by decide) (by decide)
  have hState : (c+exitCarry F.reverse 1)%10+
      (c+(b+(a+1)/10)/10)/10=exitCarry F.reverse 1 := by
    simpa only [Nat.reduceSub,Nat.zero_add] using hState3
  have hFr : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hUpper : T.headD 0≤(c+exitCarry F.reverse 1)%10+9 := by
    simpa only [←hCut3] using
      (scan4_head_bounds F ((c+(b+(a+1)/10)/10)/10) 1
        ((c+exitCarry F.reverse 1)%10) hi3).2
  exact ⟨hmap,by omega,F,(c+(b+(a+1)/10)/10)/10,
    (c+exitCarry F.reverse 1)%10,hF,hi3,hState,hCut3⟩

theorem phase22_phase24_thirteen_eight_late_sources
    (P T A W : List Nat)
    (hP : bounded P) (hT : bounded T) (hA : bounded A) (hW : bounded W)
    (hmap : 13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4)
    (hTr : exitCarry T.reverse 1=1)
    (hAword : A=aligned T 0 1)
    (hAr : exitCarry A.reverse 0=0)
    (hFinal : W++[4]=paddedScan A 1 0 9 2) :
    (13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4) ∧
    exitCarry T.reverse 1=1 ∧ A=aligned T 0 1 ∧
    exitCarry A.reverse 0=0 ∧ W++[4]=paddedScan A 1 0 9 2 ∧
    ∃ F i p, bounded F ∧ i≤1 ∧
      p+i=exitCarry F.reverse 1 ∧ T=paddedScan F i 1 p 4 ∧
      ∃ D G Z, bounded D ∧ bounded G ∧ bounded Z ∧
        ((T=9::D ∧ exitCarry D.reverse 1=1 ∧
          A=9::G ∧ G=aligned D 0 1 ∧ exitCarry G.reverse 0=0 ∧
          W=9::Z ∧ Z++[4]=paddedScan G 1 0 9 2) ∨
         (T=10::D ∧ exitCarry D.reverse 1=0 ∧
          A=0::G ∧ G=aligned D 1 1 ∧
          W=10::Z ∧ Z++[4]=paddedScan G 0 0 (exitCarry G.reverse 0) 2)) := by
  refine ⟨hmap,hTr,hAword,hAr,hFinal,?_⟩
  cases T with
  | nil =>
    have hAnil : A=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hAword
    have hNilMap : W++[4]=[12] := by
      simpa only [hAnil,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hFinal
    have hLen := congrArg List.length hNilMap
    simp only [List.length_append,List.length_cons,List.length_nil] at hLen
    have hWnil : W=[] := List.length_eq_zero_iff.mp (by omega)
    have hbad : (4:Nat)=12 := by
      simpa only [hWnil,List.nil_append,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hNilMap
    exact False.elim ((by decide : (4:Nat)≠12) hbad)
  | cons x D =>
    have hD : bounded D := fun b hb => hT b (List.mem_cons_of_mem x hb)
    obtain ⟨_,hHead,F,i,p,hF,hi,hState,hCut⟩ :=
      phase22_thirteen_eight_four_complete_cut P (x::D) hP
        (by intro he; cases he) hmap
    have hx10 : x≤10 := by simpa only [List.headD_cons] using hHead
    let q := exitCarry D.reverse 1
    have hq : q≤1 := exit_bound D.reverse 1 (by decide)
      (fun b hb => hD b (List.mem_reverse.mp hb))
    have hquot : (x+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hTr
    have hCases : (x=9 ∧ q=1) ∨ (x=10 ∧ q=0) ∨ (x=10 ∧ q=1) := by omega
    refine ⟨F,i,p,hF,hi,hState,hCut,?_⟩
    rcases hCases with h9|h10z|h10o
    · let G := aligned D 0 1
      have hA9 : A=9::G := by
        simpa only [h9.1,aligned_cons,Nat.add_zero,q,h9.2,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G] using hAword
      have hG : bounded G := by
        intro b hb
        apply hA b
        rw [hA9]
        exact List.mem_cons_of_mem 9 hb
      have hg : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun b hb => hG b (List.mem_reverse.mp hb))
      have hGq : (9+exitCarry G.reverse 0)/10=0 := by
        simpa only [hA9,List.reverse_cons,exit_append,exitCarry] using hAr
      have hGr : exitCarry G.reverse 0=0 := by omega
      have hCells : W++[4]=9::paddedScan G 1 0 9 2 := by
        simpa only [hA9,padded_scan_cons,hGr,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using hFinal
      cases W with
      | nil =>
        have hbad : (4:Nat)=9 := by
          simpa only [List.nil_append,List.headD_cons] using
            congrArg (fun X : List Nat => X.headD 0) hCells
        exact False.elim ((by decide : (4:Nat)≠9) hbad)
      | cons z Z =>
        have hZ : bounded Z := fun b hb => hW b (List.mem_cons_of_mem z hb)
        have hParts : z=9 ∧ Z++[4]=paddedScan G 1 0 9 2 :=
          List.cons.inj (by simpa only [List.cons_append] using hCells)
        exact ⟨D,G,Z,hD,hG,hZ,Or.inl
          ⟨by simpa only [h9.1],h9.2,hA9,rfl,hGr,
            by simpa only [hParts.1],hParts.2⟩⟩
    · let G := aligned D 1 1
      have hA0 : A=0::G := by
        simpa only [h10z.1,aligned_cons,Nat.add_zero,q,h10z.2,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G] using hAword
      have hG : bounded G := by
        intro b hb
        apply hA b
        rw [hA0]
        exact List.mem_cons_of_mem 0 hb
      have hg : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun b hb => hG b (List.mem_reverse.mp hb))
      have hgm : exitCarry G.reverse 0%10=exitCarry G.reverse 0 :=
        Nat.mod_eq_of_lt (by omega)
      have hCells : W++[4]=10::
          paddedScan G 0 0 (exitCarry G.reverse 0) 2 := by
        simpa only [hA0,padded_scan_cons,Nat.zero_add,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod,hgm] using hFinal
      cases W with
      | nil =>
        have hbad : (4:Nat)=10 := by
          simpa only [List.nil_append,List.headD_cons] using
            congrArg (fun X : List Nat => X.headD 0) hCells
        exact False.elim ((by decide : (4:Nat)≠10) hbad)
      | cons z Z =>
        have hZ : bounded Z := fun b hb => hW b (List.mem_cons_of_mem z hb)
        have hParts : z=10 ∧ Z++[4]=
            paddedScan G 0 0 (exitCarry G.reverse 0) 2 :=
          List.cons.inj (by simpa only [List.cons_append] using hCells)
        exact ⟨D,G,Z,hD,hG,hZ,Or.inr
          ⟨by simpa only [h10z.1],h10z.2,hA0,rfl,
            by simpa only [hParts.1],hParts.2⟩⟩
    · have h10Cut : 10::D=paddedScan F i 1 p 4 := by
        simpa only [h10o.1] using hCut
      have hDne : D≠[] := by
        intro hnil
        have hLen := congrArg List.length h10Cut
        simp only [hnil,List.length_cons,List.length_nil,padded_scan_length] at hLen
        have hFnil : F=[] := List.length_eq_zero_iff.mp (by omega)
        have hStateNil : p+i=1 := by
          simpa only [hFnil,List.reverse_nil,exitCarry] using hState
        have hbad : (10:Nat)=4+i+p := by
          simpa only [hnil,hFnil,paddedScan,digits,exitCarry,List.reverse_nil,
            List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
            List.headD_cons] using congrArg (fun X : List Nat => X.headD 0) h10Cut
        omega
      obtain ⟨G,hF9,hG,hi0,hGr,hDcut⟩ :=
        thirteen_eight_late_excess_cut F D i p 0 hF hi hDne
          (by simpa only [Nat.zero_add] using hState)
          (by simpa only [Nat.zero_add] using h10Cut)
      exact False.elim
        (padded_four_zero_scan_reverse_one_impossible G D hG hD hGr h10o.2 hDcut)

#print axioms phase22_thirteen_eight_four_complete_cut
#print axioms phase22_phase24_thirteen_eight_late_sources
end PhaseTwentyTwoThirteenEightLateHeadSources
end UniformCapLeftTailDynamics
