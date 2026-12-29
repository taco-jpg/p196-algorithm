import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenPairsSources

/-! The actual low pair10,13 is impossible in the SAME u3/K16 row.
The shared pair theorem is consumed without repeating its proof.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyFourFourThirteenElevenOneSources
open PhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
open PhaseTwentyFourSevenPairsSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeTenExclusion

private theorem state_eight_source_eleven_impossible
    (A T R : List Nat) (hA : bounded A) (hT : bounded T) (hAne : A≠[])
    (hState : Terminal16State A 8) (hAr : exitCarry A.reverse 1=0)
    (hTword : T=aligned A 1 1)
    (hmap : 11::R=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4) : False := by
  obtain ⟨a,B,t,Z,q,hAshape,ha,hB,hqword,hq,htWord,hTshape,ht,hZ,hZword⟩ :=
    aligned_first_cell A T 1 hA hT hTword hAne
  have ha7 : 7≤a := by
    have hh := (terminal16_head_bounds A 8 hState).1
    simp only [hAshape,List.cons_append,List.headD_cons] at hh
    omega
  have hquot : (a+q)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hAr
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hhead : 11=t%10+(8+(t+r)/10) := by
    simpa only [hTshape,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.headD_cons,Nat.add_zero,r] using
      congrArg (fun X : List Nat => X.headD 0) hmap
  have hs : (t+0)%10+(t+r)/10=3+0 := by omega
  have hc := seven_next_odd_choices t r 0 3 ht hr (by decide)
    (Or.inr (Or.inl rfl)) hs
  rcases hc.1 with ht3|htHigh
  · have hn : (a+1)%10+(a+q)%10≠9 := by rw [←htWord,ht3]; decide
    have hsource := nonnine_cell_unique a 1 1 q 0 ha (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht3) hn
    have hbad : (7:Nat)≤1 := by simpa only [hsource.1] using ha7
    exact (by decide : ¬((7:Nat)≤1)) hbad
  · have ht12 : t=12 := by simpa only [Nat.reduceAdd] using htHigh
    have hn : (a+1)%10+(a+q)%10≠9 := by rw [←htWord,ht12]; decide
    have hsource := nonnine_cell_unique a 5 1 q 1 ha (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht12) hn
    have hbad : (7:Nat)≤5 := by simpa only [hsource.1] using ha7
    exact (by decide : ¬((7:Nat)≤5)) hbad

theorem three_sixteen_ten_thirteen_impossible
    (B M C N W : List Nat) (hB : bounded B) (hM : bounded M)
    (hState : Terminal16State B 3) (hBr : exitCarry B.reverse 1=1)
    (hBf : exitCarry B 0=1) (hMword : M=aligned B 0 1)
    (hmap : 16::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4)
    (hCr : exitCarry C.reverse 1=1)
    (hNext : NextElevenOneRows C N (10::13::W)) : False := by
  obtain ⟨E,Z,hB9,hE,hEne,hEr,hEf,hStateE,hZword,hZ,hZr,hM9,hCmap⟩ :=
    three_sixteen_first_cut B M C hB hM hState hBr hBf hMword hmap
  obtain ⟨A,T,D,F,hA,hT,hD,hF,hAne,hDne,hAr,hAf,hTword,hRows⟩ :=
    three_sixteen_source_rows E Z C N (10::13::W) hE hZ hEne hEr hEf
      hStateE hZword hZr hCmap hCr hNext
  rcases hRows with hTwelve|hFourteen
  · rcases hTwelve with ⟨_,hStateA,_,_,hDr,hFword,_,hDmap,hVmap⟩
    have hScan : (10::13::W)++[4]=paddedScan F 0 0
        (7-0+exitCarry F.reverse 0) 2 := by
      simpa only [Nat.sub_zero] using hVmap
    obtain ⟨_,P,hP,hF3,hPr,hWmap⟩ :=
      phase24_ten_thirteen_complete_sources F W 0 hF (by decide) hScan
    obtain ⟨d,R,f,H,q,hDshape,hd,hR,hqword,hq,hfWord,hFshape,hf,hH,hHword⟩ :=
      aligned_first_cell D F 1 hD hF hFword hDne
    have hf3 : f=3 := (List.cons.inj (hFshape.symm.trans hF3)).1
    have hquot : (d+q)/10=0 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hDr
    have hn : (d+1)%10+(d+q)%10≠9 := by rw [←hfWord,hf3]; decide
    have hsource := nonnine_cell_unique d 1 1 q 0 hd (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hfWord.symm.trans hf3) hn
    have hLower : 4≤D.headD 0 := by
      have hh := (scan4_head_bounds T 0 1 (4+exitCarry T.reverse 1) (by decide)).1
      rw [←hDmap] at hh
      omega
    have hbad : (4:Nat)≤1 := by
      simpa only [hDshape,List.headD_cons,hsource.1] using hLower
    exact (by decide : ¬((4:Nat)≤1)) hbad
  · rcases hFourteen with ⟨_,hStateA,_,_,hDr,hFword,_,hDmap,hVmap⟩
    have hScan : (10::13::W)++[4]=paddedScan F 1 0
        (7-1+exitCarry F.reverse 0) 2 := by
      simpa only [Nat.reduceSub] using hVmap
    obtain ⟨_,P,hP,hF3,hPr,hWmap⟩ :=
      phase24_ten_thirteen_complete_sources F W 1 hF (by decide) hScan
    obtain ⟨d,R,f,H,q,hDshape,hd,hR,hqword,hq,hfWord,hFshape,hf,hH,hHword⟩ :=
      aligned_first_cell D F 1 hD hF hFword hDne
    have hf3 : f=3 := (List.cons.inj (hFshape.symm.trans hF3)).1
    have hquot : (d+q)/10=1 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hDr
    have hn : (d+1)%10+(d+q)%10≠9 := by rw [←hfWord,hf3]; decide
    have hsource := nonnine_cell_unique d 11 1 q 0 hd (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hfWord.symm.trans hf3) hn
    have hD11 : D=11::R := by simpa only [hsource.1] using hDshape
    have hDmap11 : 11::R=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4 := by
      simpa only [hD11] using hDmap
    exact state_eight_source_eleven_impossible A T R hA hT hAne
      hStateA hAr hTword hDmap11

#print axioms state_eight_source_eleven_impossible
#print axioms three_sixteen_ten_thirteen_impossible
end PhaseTwentyTwentyFourSixTenZeroThreeTenExclusion
end UniformCapLeftTailDynamics
