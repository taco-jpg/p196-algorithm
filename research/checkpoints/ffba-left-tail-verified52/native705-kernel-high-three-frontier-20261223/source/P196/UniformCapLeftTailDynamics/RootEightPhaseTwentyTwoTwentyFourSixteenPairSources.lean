import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroEightNineSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenPairsSources
import Lean.PrivateName

/-! The SAME phase22 image13/17 and phase24 seventh/eighth pairs.
All three surviving rows retain the true aligned inlet, reverse port
and complete terminal4 residual. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourFourThirteenElevenOneSources
open PhaseTwentyFourSevenPairsSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
macro "sixteen_pair_nonterminal_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenPairsSources
    `UniformCapLeftTailDynamics.PhaseTwentyFourSevenPairsSources.padded_nonterminal_cut))
macro "sixteen_pair_normal_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.normal_cell_state))
namespace PhaseTwentyTwoTwentyFourSixteenPairSources

private theorem padded_four_normal_cut
    (P E : List Nat) (i p b y : Nat)
    (hP : bounded P) (hi : i≤1) (hEne : E≠[])
    (hstate : p+i=b+exitCarry P.reverse 1)
    (hmap : y::E=paddedScan P i 1 p 4)
    (hlo : b≤y) (hhi : y≤b+9) :
    ∃ a A, P=a::A ∧ bounded A ∧ a≤18 ∧ (a+i)/10≤1 ∧
      E=paddedScan A ((a+i)/10) 1 ((a+exitCarry A.reverse 1)%10) 4 ∧
      (a+exitCarry A.reverse 1)%10+(a+i)/10=(y-b)+exitCarry A.reverse 1 := by
  obtain ⟨a,A,hPshape,hA,ha,hiNext,hhead,hcut⟩ :=
    sixteen_pair_nonterminal_cut P E i 1 p 4 y hP hi hEne hmap
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hs : p+i=b+(a+exitCarry A.reverse 1)/10 := by
    simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hstate
  have hc := sixteen_pair_normal_cell a i (exitCarry A.reverse 1) p b y
    ha hi hr hs hhead.symm hlo hhi
  exact ⟨a,A,hPshape,hA,ha,hiNext,hcut,hc⟩

private theorem aligned_one_one_head_source
    (E F : List Nat) (e q : Nat)
    (hE : bounded E) (hEne : E≠[]) (hFword : F=aligned E 1 1)
    (he : e≤18) (hq : q≤1)
    (hEr : exitCarry E.reverse 1=(e+q)/10)
    (hHead : F.headD 0=(e+1)%10+(e+q)%10)
    (hNonNeutral : (e+1)%10+(e+q)%10≠9) :
    ∃ H, bounded H ∧ E=e::H ∧ exitCarry H.reverse 1=q ∧
      F=((e+1)%10+(e+q)%10)::aligned H ((e+1)/10) 1 := by
  obtain ⟨a,H,hEshape⟩ : ∃ a H, E=a::H := by
    cases E with
    | nil => exact False.elim (hEne rfl)
    | cons a H => exact ⟨a,H,rfl⟩
  have ha : a≤18 := hE a (by rw [hEshape]; exact List.mem_cons_self)
  have hH : bounded H := by
    intro x hx
    apply hE x
    rw [hEshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry H.reverse 1
  have hr : r≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hquot : (a+r)/10=(e+q)/10 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry,r] using hEr
  have hsum : (a+1)%10+(a+r)%10=(e+1)%10+(e+q)%10 := by
    simpa only [hFword,hEshape,aligned_cons,List.headD_cons,r] using hHead
  have hn : (a+1)%10+(a+r)%10≠9 :=
    fun hh => hNonNeutral (hsum.symm.trans hh)
  have hc := nonnine_cell_unique a e 1 r q ha he (by decide) hr hq hquot hsum hn
  have hEs : E=e::H := by simpa only [hc.1] using hEshape
  have hHr : exitCarry H.reverse 1=q := hc.2
  have hFs : F=((e+1)%10+(e+q)%10)::aligned H ((e+1)/10) 1 := by
    simpa only [hEs,aligned_cons,hHr] using hFword
  exact ⟨H,hH,hEs,hHr,hFs⟩

abbrev SixteenPairRows (P D N V : List Nat) : Prop :=
  ∃ d a G E F H A Z,
    D=d::E ∧ P=a::G ∧ bounded G ∧ bounded E ∧ bounded F ∧
    bounded H ∧ bounded A ∧ E≠[] ∧ a≤18 ∧ (a+1)/10≤1 ∧
    F=aligned E 1 1 ∧
    E=paddedScan G ((a+1)/10) 1 ((a+exitCarry G.reverse 1)%10) 4 ∧
    (a+exitCarry G.reverse 1)%10+(a+1)/10=(d-9)+exitCarry G.reverse 1 ∧
    ((d=13 ∧ exitCarry E.reverse 1=0 ∧ E=8::H ∧ exitCarry H.reverse 1=0 ∧
        N=7::F ∧ F=17::9::A ∧ aligned H 0 1=9::A ∧ V=15::7::Z ∧
        exitCarry A.reverse 0=0 ∧ Z++[4]=paddedScan A 1 0 9 2) ∨
     (d=17 ∧ exitCarry E.reverse 1=1 ∧ E=11::H ∧ exitCarry H.reverse 1=0 ∧
        N=16::F ∧ F=3::9::A ∧ aligned H 1 1=9::A ∧ V=10::13::Z ∧
        exitCarry A.reverse 0=1 ∧ Z++[4]=paddedScan A 0 0 0 2) ∨
     (d=17 ∧ exitCarry E.reverse 1=1 ∧ E=18::H ∧ exitCarry H.reverse 1=0 ∧
        N=16::F ∧ F=17::9::A ∧ aligned H 1 1=9::A ∧ V=15::7::Z ∧
        exitCarry A.reverse 0=0 ∧ Z++[4]=paddedScan A 1 0 9 2))

theorem phase22_sixteen_pair_sources
    (P D N V : List Nat) (hP : bounded P)
    (hMap : D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4)
    (hDr : exitCarry D.reverse 1=1)
    (hNext : NextElevenOneRows D N V)
    (hPair : (∃ Z, V=10::13::Z) ∨ (∃ Z, V=15::7::Z)) :
    D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
    exitCarry D.reverse 1=1 ∧ NextElevenOneRows D N V ∧
    ((∃ Z, V=10::13::Z) ∨ (∃ Z, V=15::7::Z)) ∧
      SixteenPairRows P D N V := by
  refine ⟨hMap,hDr,hNext,hPair,?_⟩
  obtain ⟨d,E,F,hDshape,hE,hF,hEne,hRows⟩ := hNext
  rcases hRows with h03|h07|h113|h117
  · exact False.elim ((by decide : (1:Nat)≠0) (hDr.symm.trans h03.1))
  · exact False.elim ((by decide : (1:Nat)≠0) (hDr.symm.trans h07.1))
  · rcases h113 with ⟨_,hd13,hEr,hFword,hN7,hVscan⟩
    have hD13 : D=13::E := by simpa only [hd13] using hDshape
    have hCons : 13::E=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 :=
      hD13.symm.trans hMap
    obtain ⟨a,G,hPshape,hG,ha,hi,hCut,hState⟩ :=
      padded_four_normal_cut P E 1 (8+exitCarry P.reverse 1) 9 13 hP
        (by decide) hEne (by omega) hCons (by decide) (by decide)
    rcases hPair with ⟨Z,hV⟩|⟨Z,hV⟩
    · have hScan : (10::13::Z)++[4]=paddedScan F 0 0
          (7-0+exitCarry F.reverse 0) 2 := by
        simpa only [hV,Nat.sub_zero] using hVscan
      obtain ⟨_,A,hA,hFforced,hAr,hFinal⟩ :=
        phase24_ten_thirteen_complete_sources F Z 0 hF (by decide) hScan
      obtain ⟨H,hH,hE1,hHr,hFsource⟩ :=
        aligned_one_one_head_source E F 1 0 hE hEne hFword (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hEr)
          (by simpa only [hFforced,List.headD_cons,Nat.reduceAdd,Nat.reduceMod])
          (by decide)
      have hp3 : 3≤(a+exitCarry G.reverse 1)%10 := by
        have hs : (a+exitCarry G.reverse 1)%10+(a+1)/10=
            4+exitCarry G.reverse 1 := by
          simpa only [Nat.reduceSub] using hState
        omega
      have hpLe : (a+exitCarry G.reverse 1)%10≤E.headD 0 := by
        rw [hCut]
        cases G with
        | nil =>
          simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
            List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
          exact Nat.le_add_left _ _
        | cons g G =>
          rw [padded_scan_cons]
          simp only [List.headD_cons]
          exact Nat.le_add_left _ _
      have hBad : (3:Nat)≤1 := by
        simpa only [hE1,List.headD_cons] using Nat.le_trans hp3 hpLe
      exact False.elim ((by decide : ¬((3:Nat)≤1)) hBad)
    · have hScan : (15::7::Z)++[4]=paddedScan F 0 0
          (7-0+exitCarry F.reverse 0) 2 := by
        simpa only [hV,Nat.sub_zero] using hVscan
      obtain ⟨_,A,hA,hFforced,hAr,hFinal⟩ :=
        phase24_fifteen_seven_complete_sources F Z 0 hF (by decide) hScan
      obtain ⟨H,hH,hE8,hHr,hFsource⟩ :=
        aligned_one_one_head_source E F 8 0 hE hEne hFword (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hEr)
          (by simpa only [hFforced,List.headD_cons,Nat.reduceAdd,Nat.reduceMod])
          (by decide)
      have hHword : aligned H 0 1=9::A := by
        have hh : 17::aligned H 0 1=17::9::A := by
          simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
            hFsource.symm.trans hFforced
        exact (List.cons.inj hh).2
      exact ⟨13,a,G,E,F,H,A,Z,hD13,hPshape,hG,hE,hF,hH,hA,hEne,ha,hi,
        hFword,hCut,hState,Or.inl ⟨rfl,hEr,hE8,hHr,hN7,hFforced,hHword,hV,hAr,hFinal⟩⟩
  · rcases h117 with ⟨_,hd17,hEr,hFword,hN16,hVscan⟩
    have hD17 : D=17::E := by simpa only [hd17] using hDshape
    have hCons : 17::E=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 :=
      hD17.symm.trans hMap
    obtain ⟨a,G,hPshape,hG,ha,hi,hCut,hState⟩ :=
      padded_four_normal_cut P E 1 (8+exitCarry P.reverse 1) 9 17 hP
        (by decide) hEne (by omega) hCons (by decide) (by decide)
    rcases hPair with ⟨Z,hV⟩|⟨Z,hV⟩
    · have hScan : (10::13::Z)++[4]=paddedScan F 1 0
          (7-1+exitCarry F.reverse 0) 2 := by
        simpa only [hV,Nat.reduceSub] using hVscan
      obtain ⟨_,A,hA,hFforced,hAr,hFinal⟩ :=
        phase24_ten_thirteen_complete_sources F Z 1 hF (by decide) hScan
      obtain ⟨H,hH,hE11,hHr,hFsource⟩ :=
        aligned_one_one_head_source E F 11 0 hE hEne hFword (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hEr)
          (by simpa only [hFforced,List.headD_cons,Nat.reduceAdd,Nat.reduceMod])
          (by decide)
      have hHword : aligned H 1 1=9::A := by
        have hh : 3::aligned H 1 1=3::9::A := by
          simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
            hFsource.symm.trans hFforced
        exact (List.cons.inj hh).2
      exact ⟨17,a,G,E,F,H,A,Z,hD17,hPshape,hG,hE,hF,hH,hA,hEne,ha,hi,
        hFword,hCut,hState,Or.inr (Or.inl
          ⟨rfl,hEr,hE11,hHr,hN16,hFforced,hHword,hV,hAr,hFinal⟩)⟩
    · have hScan : (15::7::Z)++[4]=paddedScan F 1 0
          (7-1+exitCarry F.reverse 0) 2 := by
        simpa only [hV,Nat.reduceSub] using hVscan
      obtain ⟨_,A,hA,hFforced,hAr,hFinal⟩ :=
        phase24_fifteen_seven_complete_sources F Z 1 hF (by decide) hScan
      obtain ⟨H,hH,hE18,hHr,hFsource⟩ :=
        aligned_one_one_head_source E F 18 0 hE hEne hFword (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hEr)
          (by simpa only [hFforced,List.headD_cons,Nat.reduceAdd,Nat.reduceMod])
          (by decide)
      have hHword : aligned H 1 1=9::A := by
        have hh : 17::aligned H 1 1=17::9::A := by
          simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
            hFsource.symm.trans hFforced
        exact (List.cons.inj hh).2
      exact ⟨17,a,G,E,F,H,A,Z,hD17,hPshape,hG,hE,hF,hH,hA,hEne,ha,hi,
        hFword,hCut,hState,Or.inr (Or.inr
          ⟨rfl,hEr,hE18,hHr,hN16,hFforced,hHword,hV,hAr,hFinal⟩)⟩

#print axioms padded_four_normal_cut
#print axioms aligned_one_one_head_source
#print axioms phase22_sixteen_pair_sources
end PhaseTwentyTwoTwentyFourSixteenPairSources
end UniformCapLeftTailDynamics
