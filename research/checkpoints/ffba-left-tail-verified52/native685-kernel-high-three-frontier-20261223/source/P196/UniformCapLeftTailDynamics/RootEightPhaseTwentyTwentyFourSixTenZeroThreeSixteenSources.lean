import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenNextTenFifteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenOneSources

/-! SAME u3/K16 source cuts. Both terminal16 states and terminal4 suffix
maps are retained. No scalar enumeration. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyFourFourThirteenElevenOneSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeSixteenSources

private theorem low_aligned_upper_thirteen_nine
    (b q a : Nat) (hb : b≤13) (hq : q≤1) (hquot : (b+q)/10=1)
    (hcoeff : a=(b+0)%10+(b+q)%10) (ha : a=9 ∨ a=18) :
    b=9 ∧ q=1 ∧ a=9 := by
  have hleft : b/10=0 ∨ b/10=1 := by omega
  rcases ha with ha9|ha18 <;> rcases hleft with hl|hl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

theorem three_sixteen_first_cut
    (B M C : List Nat) (hB : bounded B) (hM : bounded M)
    (hState : Terminal16State B 3) (hBr : exitCarry B.reverse 1=1)
    (hBf : exitCarry B 0=1) (hMword : M=aligned B 0 1)
    (hmap : 16::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4) :
    ∃ E Z, B=9::E ∧ bounded E ∧ E≠[] ∧ exitCarry E.reverse 1=1 ∧
      exitCarry E 0=1 ∧ Terminal16State E 6 ∧
      Z=aligned E 0 1 ∧ bounded Z ∧ exitCarry Z.reverse 1=0 ∧
      M=9::Z ∧ C=paddedScan Z 0 1 9 4 := by
  have hUpper := (terminal16_head_bounds B 3 hState).2
  have hBne : B≠[] := by
    intro hn
    have hbad : (16:Nat)≤13 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hUpper
    exact (by decide : ¬((16:Nat)≤13)) hbad
  obtain ⟨b,E,a,Z,q,hBshape,hb,hE,hqword,hq,haWord,hMshape,ha,hZ,hZword⟩ :=
    aligned_first_cell B M 0 hB hM hMword hBne
  have hb13 : b≤13 := by
    simpa only [hBshape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
  have hquot : (b+q)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hBr
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hcells : 16::C=(a%10+(7+(a+r)/10))::
      paddedScan Z (a/10) 1 ((a+r)%10) 4 := by
    have hh := hmap
    rw [hMshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : 16=a%10+(7+(a+r)/10) := (List.cons.inj hcells).1
  have hcut : C=paddedScan Z (a/10) 1 ((a+r)%10) 4 := (List.cons.inj hcells).2
  have hs : (a+0)%10+(a+r)/10=9+0 := by omega
  have hc := seven_next_odd_choices a r 0 9 ha hr (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hs
  have hChoices : a=9 ∨ a=18 := by simpa only [Nat.reduceAdd] using hc.1
  have hsource := low_aligned_upper_thirteen_nine b q a hb13 hq hquot haWord hChoices
  have hB9 : B=9::E := by simpa only [hsource.1] using hBshape
  have hEr : exitCarry E.reverse 1=1 := hqword.symm.trans hsource.2.1
  have hEf : exitCarry E 0=1 := by
    simpa only [hB9,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBf
  have hEne : E≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hEf
    exact (by decide : (0:Nat)≠1) hbad
  have hStateE : Terminal16State E 6 := by
    have hh := terminal16_normal_step E 3 9
      (by simpa only [hB9] using hState) (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hZword' : Z=aligned E 0 1 := by
    simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hZword
  have hr0 : r=0 := by
    have hdiv : (9+r)/10=0 := by
      simpa only [hsource.2.2,Nat.reduceDiv] using hc.2
    omega
  have hM9 : M=9::Z := by simpa only [hsource.2.2] using hMshape
  have hCmap : C=paddedScan Z 0 1 9 4 := by
    simpa only [hsource.2.2,hr0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut
  exact ⟨E,Z,hB9,hE,hEne,hEr,hEf,hStateE,hZword',hZ,hr0,hM9,hCmap⟩

theorem three_sixteen_source_rows
    (E Z C N V : List Nat) (hE : bounded E) (hZ : bounded Z) (hEne : E≠[])
    (hEr : exitCarry E.reverse 1=1) (hEf : exitCarry E 0=1)
    (hState : Terminal16State E 6) (hZword : Z=aligned E 0 1)
    (hZr : exitCarry Z.reverse 1=0) (hCmap : C=paddedScan Z 0 1 9 4)
    (hCr : exitCarry C.reverse 1=1) (hNext : NextElevenOneRows C N V) :
    ∃ A T D F, bounded A ∧ bounded T ∧ bounded D ∧ bounded F ∧
      A≠[] ∧ D≠[] ∧ exitCarry A.reverse 1=0 ∧ exitCarry A 1=1 ∧
      T=aligned A 1 1 ∧
      ((E=12::A ∧ Terminal16State A 6 ∧ Z=4::T ∧ C=13::D ∧
          exitCarry D.reverse 1=0 ∧ F=aligned D 1 1 ∧ N=7::F ∧
          D=paddedScan T 0 1 (4+exitCarry T.reverse 1) 4 ∧
          V++[4]=paddedScan F 0 0 (7+exitCarry F.reverse 0) 2) ∨
       (E=14::A ∧ Terminal16State A 8 ∧ Z=8::T ∧ C=17::D ∧
          exitCarry D.reverse 1=1 ∧ F=aligned D 1 1 ∧ N=16::F ∧
          D=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4 ∧
          V++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2)) := by
  obtain ⟨e,A,a,T,q,hEshape,he,hA,hqword,hq,haWord,hZshape,ha,hT,hTword⟩ :=
    aligned_first_cell E Z 0 hE hZ hZword hEne
  have hquot : (e+q)/10=1 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hEr
  let r := exitCarry T.reverse 1
  have hr : r≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hZero : (a+r)/10=0 := by
    simpa only [hZshape,List.reverse_cons,exit_append,exitCarry,r] using hZr
  have haMod : a%10=a := Nat.mod_eq_of_lt (by omega)
  obtain ⟨d,D,F,hCshape,hD,hF,hDne,hRows⟩ := hNext
  have hcells : d::D=(a%10+9)::paddedScan T (a/10) 1 ((a+r)%10) 4 := by
    have hh := hCmap
    rw [hCshape,hZshape,padded_scan_cons] at hh
    simpa only [Nat.add_zero,r] using hh
  have hhead : d=a%10+9 := (List.cons.inj hcells).1
  have hcut : D=paddedScan T (a/10) 1 ((a+r)%10) 4 := (List.cons.inj hcells).2
  rcases hRows with h03|h07|h113|h117
  · exact False.elim ((by decide : (1:Nat)≠0) (hCr.symm.trans h03.1))
  · exact False.elim ((by decide : (1:Nat)≠0) (hCr.symm.trans h07.1))
  · rcases h113 with ⟨_,hd13,hDr,hFword,hNshape,hVmap⟩
    have ha4 : a=4 := by rw [haMod] at hhead; omega
    have hn : (e+0)%10+(e+q)%10≠9 := by rw [←haWord,ha4]; decide
    have hsource := nonnine_cell_unique e 12 0 q 0 he (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha4) hn
    have hE12 : E=12::A := by simpa only [hsource.1] using hEshape
    have hAr : exitCarry A.reverse 1=0 := hqword.symm.trans hsource.2
    have hAf : exitCarry A 1=1 := by
      simpa only [hE12,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hEf
    have hAne : A≠[] := by
      intro hz
      have hbad : (1:Nat)=0 := by simpa only [hz,List.reverse_nil,exitCarry] using hAr
      exact (by decide : (1:Nat)≠0) hbad
    have hStateA : Terminal16State A 6 := by
      have hh := terminal16_normal_step A 6 12
        (by simpa only [hE12] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hTword' : T=aligned A 1 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hTword
    have hZ4 : Z=4::T := by simpa only [ha4] using hZshape
    have hC13 : C=13::D := by simpa only [hd13] using hCshape
    have hmod : (4+r)%10=4+r := Nat.mod_eq_of_lt (by omega)
    have hDmap : D=paddedScan T 0 1 (4+exitCarry T.reverse 1) 4 := by
      simpa only [ha4,Nat.reduceDiv,hmod,r] using hcut
    exact ⟨A,T,D,F,hA,hT,hD,hF,hAne,hDne,hAr,hAf,hTword',
      Or.inl ⟨hE12,hStateA,hZ4,hC13,hDr,hFword,hNshape,hDmap,hVmap⟩⟩
  · rcases h117 with ⟨_,hd17,hDr,hFword,hNshape,hVmap⟩
    have ha8 : a=8 := by rw [haMod] at hhead; omega
    have hn : (e+0)%10+(e+q)%10≠9 := by rw [←haWord,ha8]; decide
    have hsource := nonnine_cell_unique e 14 0 q 0 he (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha8) hn
    have hE14 : E=14::A := by simpa only [hsource.1] using hEshape
    have hAr : exitCarry A.reverse 1=0 := hqword.symm.trans hsource.2
    have hAf : exitCarry A 1=1 := by
      simpa only [hE14,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hEf
    have hAne : A≠[] := by
      intro hz
      have hbad : (1:Nat)=0 := by simpa only [hz,List.reverse_nil,exitCarry] using hAr
      exact (by decide : (1:Nat)≠0) hbad
    have hStateA : Terminal16State A 8 := by
      have hh := terminal16_normal_step A 6 14
        (by simpa only [hE14] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hTword' : T=aligned A 1 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hTword
    have hZ8 : Z=8::T := by simpa only [ha8] using hZshape
    have hC17 : C=17::D := by simpa only [hd17] using hCshape
    have hmod : (8+r)%10=8+r := Nat.mod_eq_of_lt (by omega)
    have hDmap : D=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4 := by
      simpa only [ha8,Nat.reduceDiv,hmod,r] using hcut
    exact ⟨A,T,D,F,hA,hT,hD,hF,hAne,hDne,hAr,hAf,hTword',
      Or.inr ⟨hE14,hStateA,hZ8,hC17,hDr,hFword,hNshape,hDmap,hVmap⟩⟩

#print axioms low_aligned_upper_thirteen_nine
#print axioms three_sixteen_first_cut
#print axioms three_sixteen_source_rows
end PhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
end UniformCapLeftTailDynamics
