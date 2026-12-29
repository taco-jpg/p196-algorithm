import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSixTenZeroThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenOneSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The u3/K12 cut retains the SAME terminal16 state and terminal4 map.
No search, census, or native execution. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwoSixTenZeroThreeSevenSources
open PhaseTwentyFourFourThirteenElevenOneSources
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeTwelveCut

theorem three_twelve_first_cut
    (B M C N V : List Nat)
    (hB : bounded B) (hM : bounded M) (hC : bounded C) (hN : bounded N)
    (hState : Terminal16State B 3) (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1)
    (hKmap : 12::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4)
    (hCr : exitCarry C.reverse 1=0) (hNword : N=aligned C 1 1)
    (hVmap : (11::V)++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) :
    ∃ E M1 D F, B=12::E ∧ bounded E ∧ exitCarry E.reverse 1=1 ∧
      Terminal16State E 9 ∧ M1=aligned E 1 1 ∧ bounded M1 ∧ M=5::M1 ∧
      C=7::D ∧ bounded D ∧ D≠[] ∧ exitCarry D.reverse 1=1 ∧
      F=aligned D 0 1 ∧ bounded F ∧ N=16::F ∧
      C=paddedScan M1 0 1 (5+exitCarry M1.reverse 1) 4 ∧
      V++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2 := by
  have hUpper := (terminal16_head_bounds B 3 hState).2
  have hBne : B≠[] := by
    intro hn
    have hbad : (16:Nat)≤13 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    exact (by decide : ¬((16:Nat)≤13)) hbad
  obtain ⟨b,E,a,M1,q,hBshape,hb,hE,hqword,hq,haWord,hMshape,ha,hM1,hM1word⟩ :=
    aligned_first_cell B M 0 hB hM hMword hBne
  have hb13 : b≤13 := by
    simpa only [hBshape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
  have hquot : (b+q)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hBr
  let r := exitCarry M1.reverse 1
  have hr : r≤1 := exit_bound M1.reverse 1 (by decide)
    (fun x hx => hM1 x (List.mem_reverse.mp hx))
  have hcells : 12::C=(a%10+(7+(a+r)/10))::
      paddedScan M1 (a/10) 1 ((a+r)%10) 4 := by
    have hh := hKmap
    rw [hMshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : 12=a%10+(7+(a+r)/10) := (List.cons.inj hcells).1
  have hcut : C=paddedScan M1 (a/10) 1 ((a+r)%10) 4 := (List.cons.inj hcells).2
  have hstateA : (a+0)%10+(a+r)/10=5+0 := by omega
  have hc := six_ten_zero_odd_choices a r 0 5 ha hr (by decide)
    (Or.inr (Or.inr (Or.inl rfl))) hstateA
  have ha5 : a=5 := by
    rcases hc.1 with h5|h14
    · exact h5
    · have ha14 : a=14 := by simpa only [Nat.reduceAdd] using h14
      have hn : (b+0)%10+(b+q)%10≠9 := by rw [←haWord,ha14]; decide
      have hsource := nonnine_cell_unique b 17 0 q 0 hb (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha14) hn
      have hbad : (17:Nat)≤13 := by simpa only [hsource.1] using hb13
      exact False.elim ((by decide : ¬((17:Nat)≤13)) hbad)
  have hn : (b+0)%10+(b+q)%10≠9 := by rw [←haWord,ha5]; decide
  have hsource := nonnine_cell_unique b 12 0 q 1 hb (by decide) (by decide) hq
    (by decide)
    (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
    (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha5) hn
  have hB12 : B=12::E := by simpa only [hsource.1] using hBshape
  have hEr : exitCarry E.reverse 1=1 := hqword.symm.trans hsource.2
  have hM1word' : M1=aligned E 1 1 := by
    simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hM1word
  have hM5 : M=5::M1 := by simpa only [ha5] using hMshape
  have hStateE : Terminal16State E 9 := by
    have hh := terminal16_normal_step E 3 12
      (by simpa only [hB12] using hState) (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hmod : (5+r)%10=5+r := Nat.mod_eq_of_lt (by omega)
  have hCmap : C=paddedScan M1 0 1 (5+r) 4 := by
    simpa only [ha5,Nat.reduceDiv,hmod] using hcut
  have hClower : 5≤C.headD 0 := by
    have hh := (scan4_head_bounds M1 0 1 (5+r) (by decide)).1
    rw [←hCmap] at hh
    omega
  have hSix := phase24_four_thirteen_eleven_one_sources C N V hC hN hNword
    (Or.inl ⟨hCr,hVmap⟩)
  obtain ⟨d,D,F,hCshape,hD,hF,hDne,hRows⟩ := hSix.2.2
  rcases hRows with h03|h07|h113|h117
  · have hbad : (5:Nat)≤3 := by
      simpa only [hCshape,List.headD_cons,h03.2.1] using hClower
    exact False.elim ((by decide : ¬((5:Nat)≤3)) hbad)
  · rcases h07 with ⟨_,hd7,hDr,hFword,hNshape,hVcut⟩
    have hC7 : C=7::D := by simpa only [hd7] using hCshape
    exact ⟨E,M1,D,F,hB12,hE,hEr,hStateE,hM1word',hM1,hM5,hC7,hD,hDne,
      hDr,hFword,hF,hNshape,hCmap,hVcut⟩
  · exact False.elim ((by decide : (0:Nat)≠1) (hCr.symm.trans h113.1))
  · exact False.elim ((by decide : (0:Nat)≠1) (hCr.symm.trans h117.1))

#print axioms three_twelve_first_cut
end PhaseTwentyTwentyFourSixTenZeroThreeTwelveCut
end UniformCapLeftTailDynamics
